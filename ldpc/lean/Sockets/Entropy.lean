module
public import Sockets.Site
public import Selection.CloudEntropy
public import Selection.TensorEntropy

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S T Q Y : Type} [Fintype S] [Fintype Q] {k d m n : ℕ} {a b c h t : ℝ}
  {L K U V : Rate S} {D E : Fin k → Rate S} {v : S → ℝ}
  {p : Dist S} {μ ν : Fin k → Trial Q} {q : Fin k → Dist Q}
  {W : Rate (Config Q k)}

/-- The expected remaining uncertainty after reading one channel. -/
def remaining (p : Dist S) (L : Rate S) := av (out p L) entropy

theorem known_atoms (p : Dist S) (L : Rate S) :
    known p L = p.E fun i => gain L (atom i) := by
  simp only [known,gain,ridge,Selection.Dist.atom_E]

theorem Chan.site_entropy (l : Chan L a) (p : Dist S) :
    remaining p L = entropy p - known p L + gain L p := by
  let F := fun x (v : S → ℝ) => xl (v x)
  let G := fun x (v : S → ℝ) => log (p x) * v x
  have hf (x) : Continuous (F x) := continuous_mul_log.comp (continuous_apply _)
  have hg (x) : Continuous (G x) := continuous_const.mul (continuous_apply _)
  have hc : Continuous fun v => xl (p.E v) := continuous_mul_log.comp (E_vector_ct p)
  have hd : Continuous fun v => p.E fun x => F x v := Dist.continuous_E continuous_const hf
  have hu : Continuous fun v => p.E fun x => G x v := Dist.continuous_E continuous_const hg
  have he : remaining p L =
      L (fun v => xl (p.E v) - p.E (fun x => F x v) - p.E (fun x => G x v)) := by
    rw [remaining,l.out_test _ entropy_ct]
    exact Supports.eq l.supp l.toRules (wt_ct p p entropy_ct) ((hc.sub hd).sub hu)
      fun v hv => weighted_entropy p (box_nn hv)
  have hF (x) : L (F x) = gain L (atom x) := by
    rw [l.information]
    change _ = L fun v => xl ((atom x).E v)
    simp only [Selection.Dist.atom_E]
    rfl
  have hG (x) : L (G x) = log (p x) := by
    unfold G
    rw [l.left _ (continuous_apply x),l.coord,mul_one]
  rw [he,l.sub (f := fun v => xl (p.E v) - p.E (fun x => F x v)) (hc.sub hd) hu,
    l.sub hc hd,l.average p hf,l.average p hg,p.eq hF,p.eq hG,known_atoms,l.information]
  change _ = -p.E (fun i => log (p i)) - _ + L (fun v => xl (p.E v))
  ring

theorem Chan.out_atom (l : Chan L a) (x : S) : out (atom x) L = pureLaw (atom x) := by
  classical
  refine av_ext fun f hf => ?_
  rw [l.out_test _ hf,av_pure]
  refine Eq.trans ?_ ((l.left (f (atom x)) (continuous_apply x)).trans (by rw [l.coord,mul_one]))
  refine Supports.eq l.supp l.toRules (wt_ct _ _ hf) (continuous_const.mul (continuous_apply x))
    fun v hv => ?_
  have hw : (atom x : S → ℝ) * v = v x • (atom x : S → ℝ) := by
    funext y
    by_cases hy : x = y <;> simp [atom_apply,hy]
  rw [hw,weighted_scale _ _ (Dist.nn _) (hv x).1,weighted_dist,mul_comm]

theorem known_both (l : Chan L a) (r : Chan K b) (p : Dist S) :
    known p (L ⋆ₛ K) = known p L + known p K := by
  simp only [known_atoms,l.chain r,l.out_atom,av_pure,Dist.add]

theorem known_skip (p : Dist S) : known p skipObs = 0 := by
  simp only [known_atoms,gain_skip,p.const]

theorem known_stack (ha : 1 ≤ a) (h : ∀ i, Chan (D i) a) (p : Dist S) :
    known p (stack D) = ∑ i, known p (D i) := by
  induction k with
  | zero => simp [known_skip]
  | succ k ih =>
    have ht (i : Fin k) : Chan (Fin.tail D i) a := h i.succ
    rw [stack_next,known_both (h 0) (stack_chan ha ht),ih ht,Fin.sum_univ_succ]
    rfl

theorem known_mix (D : Rate S) (t : ℝ) (p : Dist S) :
    known p ((1-t) • skipObs + t • D) = t * known p D := by
  unfold known
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Dist.add,Dist.left]
  change (1-t) * known p skipObs + _ = _
  rw [known_skip,mul_zero,zero_add]

end
end Sockets

