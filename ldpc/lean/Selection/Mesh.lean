module
public import Selection.OrderedJensen

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {J : Type} [Fintype J] {V : J → Q → ℝ} {ε T : ℝ} {μ ν : Trial Q}

structure Mesh (V : J → Q → ℝ) (a b ε : ℝ) : Prop where
  mem : ∀ i, V i ∈ box Q a b
  covers : ∀ v ∈ box Q a b, ∃ i, ∀ μ : Trial Q, |probe μ v - probe μ (V i)| ≤ ε

theorem compact_box (Q : Type) [Fintype Q] (a b : ℝ) : IsCompact (box Q a b) := by
  have he : box Q a b = Set.Icc (fun _ : Q => a) (fun _ => b) := by
    ext x
    exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,fun h i => ⟨h.1 i,h.2 i⟩⟩
  rw [he]
  exact isCompact_Icc

theorem probe_lip (ha : 0 < a) {v w : Q → ℝ} (hv : v ∈ box Q a b) (hw : w ∈ box Q a b)
    (μ : Trial Q) : |probe μ v - probe μ w| ≤ logJump a b * dist v w := by
  refine av_dist μ (ridge_p v) (ridge_p w) (fun p =>
    (phi_lip ha (p.bounds hv) (p.bounds hw)).trans
      (mul_le_mul_of_nonneg_left ?_ (logJump_nn _ _)))
  rw [← p.sub]
  exact p.abs_bound fun i => (Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist v w i)

theorem exists_mesh (Q : Type) [Fintype Q] (b : ℝ) (ha : 0 < a) (he : 0 < ε) :
    ∃ (m : ℕ) (V : Fin m → Q → ℝ), Mesh V a b ε := by
  have hl := logJump_nn a b
  let r := ε / (logJump a b + 1)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨s,hs,hf,hc⟩ := (compact_box Q a b).finite_cover_balls hr
  let : Fintype s := hf.fintype
  let e := Fintype.equivFin s
  refine ⟨_,fun i => (e.symm i).val,fun i => hs (e.symm i).property,?_⟩
  intro v hv
  obtain ⟨w,hw,hd⟩ := Set.mem_iUnion₂.mp (hc hv)
  refine ⟨e ⟨w,hw⟩,?_⟩
  intro μ
  rw [e.symm_apply_apply]
  refine (probe_lip ha hv (hs hw) μ).trans ?_
  have hd' := (le_div_iff₀ (show 0 < logJump a b + 1 by positivity)).mp
    (Metric.mem_ball.mp hd).le
  linarith [dist_nonneg (x := v) (y := w)]

omit [Fintype J] in
theorem Mesh.energy_le (g : Mesh V a b ε) (H : Window W a b)
    (h : ∀ i, probe μ (V i) ≤ probe ν (V i) + C) :
    energy W μ ≤ energy W ν + (k:ℝ) * (C + 2*ε) := by
  apply energy_bound
  intro i u
  obtain ⟨j,hj⟩ := g.covers _ (slice_mem H.mem u i)
  linarith [(abs_le.mp (hj μ)).2,(abs_le.mp (hj ν)).1,h j]

def netRate (V : J → Q → ℝ) : Rate Q := ∑ i, point (V i)

omit [Fintype Q] in
theorem net_mass (V : J → Q → ℝ) : mass (netRate V) = Fintype.card J := by
  simp [netRate,mass,Finset.sum_apply,point]

theorem Mesh.marked (g : Mesh V a b ε) (ha : 0 ≤ a) (hb : 1 ≤ b) :
    Marked (netRate V) a b :=
  marked_sum univ ha hb fun i _ => Marked.single ha hb (g.mem i)

theorem Mesh.rest (g : Mesh V a b ε) (ha : 0 ≤ a) (hb : 1 ≤ b) (j : J) :
    ∃ K : Rate Q, Marked K a b ∧ netRate V = point (V j) + K := by
  classical
  exact ⟨∑ i ∈ univ.erase j, point (V i),
    marked_sum _ ha hb fun i _ => Marked.single ha hb (g.mem i),
    (add_sum_erase _ (fun i => point (V i)) (mem_univ j)).symm⟩

def netDev [NeZero n] (V : J → Q → ℝ) (ρ : Trial (Config Q n)) :=
  ∑ i, scoreDev ρ (V i)

theorem Mesh.pooled_compare [NeZero n] (g : Mesh V a b ε) (H : Window W a b)
    (p : Dist Q) (ρ : Trial (Config Q n)) :
    energy W (pooled p ρ) ≤ av ρ (fun q => energy W (empirical q)) +
      (k:ℝ) * (netDev V ρ + 2*ε) := by
  let d (q : Dist (Config Q n)) (i : J) := |probe (empirical q) (V i) - probe (pooled p ρ) (V i)|
  have hc (i) : Continuous fun q => d q i :=
    (((av_ct (ridge_p (V i))).comp empirical_ct).sub continuous_const).abs
  have h (q : Dist (Config Q n)) :
      energy W (pooled p ρ) ≤ energy W (empirical q) + (k:ℝ) * ((∑ i, d q i) + 2*ε) := by
    refine g.energy_le H fun i => sub_le_iff_le_add'.mp ?_
    exact ((neg_sub _ _).symm.trans_le (neg_le_abs _)).trans
      (single_le_sum (f := d q) (fun _ _ => abs_nonneg _) (mem_univ i))
  have hs : Continuous fun q => ∑ i, d q i := continuous_finsetSum _ fun i _ => hc i
  have hu : Continuous fun q : Dist (Config Q n) => energy W (empirical q) :=
    energy_ct continuous_const empirical_ct
  have hd : Continuous fun q => (k:ℝ) * ((∑ i, d q i) + 2*ε) :=
    continuous_const.mul (hs.add continuous_const)
  have hh := av_mono ρ continuous_const (hu.add hd) h
  change av ρ (fun _ => energy W (pooled p ρ)) ≤
    av ρ (fun q => energy W (empirical q) + (k:ℝ) * ((∑ i, d q i) + 2*ε)) at hh
  rw [av_const,av_add ρ hu hd,av_left,av_add ρ hs continuous_const,av_const,
    av_sum univ (f := d) (fun i _ => hc i)] at hh
  simpa only [netDev,scoreDev,dev,d,probe,av_pooled p ρ (ridge_p _)] using hh

end
end Selection

