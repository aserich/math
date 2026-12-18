module
public import Selection.Entropy
public import Selection.Reading

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q T I : Type} [Fintype S] [Fintype Q] [Fintype T] [Fintype I] [DecidableEq I]
  {p q : Dist S} {k : ℕ} {u : Fin k → Dist Q} {μ : Trial Q} {W : (Fin k → Q) → ℝ}
  {v : S → ℝ} {a s t b : ℝ} {L : Rate S}

/-- Conditional KL divergence, averaged over the true label. -/
def known (p : Dist S) (L : Rate S) := p.E fun i => L fun v => phi (v i)

theorem Valid.update_atom (l : Valid L b) (x : S) : update (atom x) L = pureLaw (atom x) := by
  classical
  refine av_ext fun f hf => ?_
  have h : av (update (atom x) L) f = refMean L (readTest (atom x) id f) := ref_update l _ id hf
  rw [h,av_pure]
  have he : refMean L (readTest (atom x) id f) = refMean L (fun v => f (atom x) * v x) := by
    refine l.observe_eq (test_growth _ _ hf) ((growth_coord x).left _) zero_le_one fun v hv => ?_
    have hw : (atom x : S → ℝ) * (v ∘ id) = v x • (atom x : S → ℝ) := by
      funext y
      by_cases hy : x = y <;> simp [atom_apply,hy]
    rw [readTest,hw,weighted_scale _ _ (Dist.nn _) (hv x),weighted_dist,mul_comm]
  rw [he,l.ref_left (continuous_apply x),l.ref_one,mul_one]

theorem Valid.cost_atom (l : Valid L b) (i : S) :
    cost (atom i) L = L (fun v => phi (v i)) := by
  obtain ⟨hl,hu⟩ := l.cost_bounds (atom i)
  rw [l.update_atom,av_pure] at hu
  rw [le_antisymm hu hl]
  simp only [gain,ridge,Dist.atom_E]

theorem growth_xl (i : S) : Growth fun v : S → ℝ => xl (v i) := by
  simpa only [lik,Function.comp_id,Dist.atom_E,xl] using lik_growth (atom i) id

theorem Valid.ref_xl (l : Valid L b) (i : S) :
    refMean L (fun v => xl (v i)) = L (fun v => phi (v i)) := by
  have he : cost (atom i) L = refMean L (fun v => lik (atom i) id v * log (lik (atom i) id v)) :=
    ref_cost L _ id
  rw [l.cost_atom] at he
  simpa only [lik,Function.comp_id,Dist.atom_E,xl] using he.symm

theorem Valid.cloud_entropy (l : Valid L b) (p : Dist S) :
    av (update p L) entropy = entropy p - known p L + cost p L := by
  have ht : av (update p L) entropy = refMean L (readTest p id entropy) := ref_update l _ id entropy_ct
  have hc : cost p L = refMean L (fun v => xl (p.E v)) := ref_cost L p id
  have hg : Growth (fun v => xl (p.E v)) := lik_growth p id
  let F := fun x (v : S → ℝ) => xl (v x)
  let G := fun x (v : S → ℝ) => log (p x) * v x
  have hf (x) : Growth (F x) := growth_xl x
  have hu (x) : Growth (G x) := (growth_coord x).left _
  have he : refMean L (readTest p id entropy) =
      refMean L (fun v => xl (p.E v) - p.E (fun x => F x v) - p.E (fun x => G x v)) :=
    l.observe_eq (test_growth _ _ entropy_ct)
      ((hg.sub (Growth.average p hf)).sub (Growth.average p hu)) zero_le_one
      (fun _ hv => weighted_entropy p hv)
  rw [ht,he,l.ref_sub (hg.sub (Growth.average p hf)) (Growth.average p hu),
    l.ref_sub hg (Growth.average p hf),l.ref_average p hf,l.ref_average p hu,← hc]
  have hF (x) : refMean L (F x) = L (fun v => phi (v x)) := l.ref_xl x
  have hG (x) : refMean L (G x) = log (p x) := by
    unfold G
    rw [l.ref_left (continuous_apply x),l.ref_one,mul_one]
  rw [p.eq hF,p.eq hG]
  unfold entropy known
  ring

end
end Selection

