module

public import OddSpin.Axes
public import OddSpin.Gram

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal RealInnerProductSpace

namespace OddSpin.Join

noncomputable section

/-!
Distinct features force strictly positive midpoint gaps on sufficiently
short segments even in the presence of a large Poisson background.
-/
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Counts → ℝ} {R : Counts → E} {C B : ℝ}

def diff (F : Counts → ℝ) (n : Counts) : ℝ := F (n+right) - F (n+left)

namespace Joining

omit [CompleteSpace E] in
theorem diff_gap (h : Joining F R C) :
    diff F left - diff F right = ‖R left - R right‖^2 := by
  simp only [diff,h.identity,norm_sub_sq_real,real_inner_self_eq_norm_sq,
    real_inner_comm (R left) (R right)]
  ring

theorem shift_log (h : Joining F R C) (r : Rates) (n : Counts) :
    shift r F n = F n + pressure F r - ⟪R n,features R r⟫ := by
  unfold shift features pressure
  simp_rw [h.identity]
  rw [integral_sub (f := fun m => F n + F m)
    ((integrable_const (F n)).add (h.int_log r)) ((h.int_feat r).const_inner _),
    integral_add (integrable_const _) (h.int_log r),integral_inner (h.int_feat r)]
  simp

omit [CompleteSpace E] in
theorem int_log_trans (h : Joining F R C) (r : Rates) (n : Counts) :
    Integrable (fun m => F (n+m)) (law r) := by
  apply ((integrable_const (C*size n)).add ((size_integrable r).const_mul C)).mono' .of_discrete
  refine Eventually.of_forall fun m => ?_
  change ‖F (n+m)‖ ≤ C * size n + C * size m
  rw [Real.norm_eq_abs, ← mul_add, ← size_add]
  exact h.growth _

theorem shift_diff (h : Joining F R C) (r : Rates) (n : Counts) :
    shift r (diff F) n = diff F n - ⟪R (n+right)-R (n+left),features R r⟫ := by
  unfold shift diff
  simp_rw [add_right_comm n _ right, add_right_comm n _ left]
  rw [integral_sub (h.int_log_trans r _) (h.int_log_trans r _)]
  change shift r F (n+right) - shift r F (n+left) = _
  rw [h.shift_log, h.shift_log, inner_sub_left]
  ring

theorem distinguish (h : Joining F R C) (hb : ∀ n, |diff F n| ≤ B)
    (hd : R left ≠ R right) (r : Rates) {a : ℝ≥0} (ha : 0 < (a:ℝ))
    (hs : (a:ℝ) * (‖R left-R right‖^2+4*B) < ‖R left-R right‖^2) :
    features R (r+(a,0)) ≠ features R (r+(0,a)) := by
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hd))
  rw [← h.diff_gap] at hs hp
  have hv := shift_axes hb (sub_pos.mp hp) ha hs
  intro he
  have eq : shift (r+(a,0)) (diff F) = shift (r+(0,a)) (diff F) := by
    funext n
    rw [h.shift_diff, h.shift_diff, he]
  rw [shift_add hb, shift_add hb] at eq
  have hc := shift_injective (shift_bound hb _) (shift_bound hb _) _ eq
  exact hv.ne (congrFun hc.symm 0)

theorem local_strict (h : Joining F R C) (hb : ∀ n, |diff F n| ≤ B)
    (hd : R left ≠ R right) {d : ℝ≥0} (hd0 : 0 < (d:ℝ))
    {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hst : s < t)
    (ha : (d:ℝ)/2*(t-s)*(‖R left-R right‖^2+4*B) < ‖R left-R right‖^2) :
    site F d s + site F d t < 2*site F d ((s+t)/2) := by
  let r : Rates := ((d/2)*(1-t).toNNReal,(d/2)*s.toNNReal)
  let a := (d/2)*(t-s).toNNReal
  have he : (a:ℝ) = (d:ℝ)/2*(t-s) := by
    simp [a, Real.coe_toNNReal _ (sub_nonneg.mpr hst.le)]
  have he1 : rates (d/2) s = r + (a,0) := by
    ext <;> simp [rates,r,he,Real.coe_toNNReal _ (sub_nonneg.mpr ht.2),
      Real.coe_toNNReal _ (sub_nonneg.mpr hs.2)]
    ring
  have he2 : rates (d/2) t = r + (0,a) := by
    ext <;> simp [rates,r,he,Real.coe_toNNReal _ ht.1, Real.coe_toNNReal _ hs.1]
    ring
  apply sub_pos.mp
  rw [h.midpoint d hs ht, he1,he2]
  apply sq_pos_of_pos
  exact norm_pos_iff.mpr (sub_ne_zero.mpr
    (h.distinguish hb hd _ (by rw [he]; exact mul_pos (by positivity) (sub_pos.mpr hst))
      (by rw [he]; exact ha)))

end Joining

end
end OddSpin.Join
