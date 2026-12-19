module

public import Capacity.Overhead

/-! Block error including estimation, with the exponent measured in
physical symbols including training. -/
@[expose] public section
namespace Capacity
open Filter Finset Real
open scoped Topology
noncomputable section

namespace MAC.Family
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
    (A : Family X) (R : ι → ℝ) (Y : Type) [Fintype Y]

theorem bound_nn (s : ℕ) : 0 ≤ A.bound R s Y := by
  have := (A.net s).error_nn s
  unfold bound Net.trainedBound
  positivity

omit [DecidableEq ι] in
theorem pilot_tail (p : ℕ) :
    Tendsto (fun s ↦ (A.uses s:ℝ)^p*(1/2:ℝ)^(15^s)) atTop (𝓝 0) := by
  have hv := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul ((A.U.B:ℝ)^p)
  rw [mul_zero] at hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [A.plan.gap_le p] with s hs
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) A.U.B) _))
  rw [uses,Nat.cast_mul,mul_pow]
  ring

theorem extra_error (p : ℕ) :
    Tendsto (fun s ↦ (A.uses s:ℝ)^p*A.bound R s Y) atTop (𝓝 0) := by
  let c := (Fintype.card A.U.P.Visible:ℝ)*Fintype.card (A.Obs R Y)
  let d := ((∑ i,⌈R i⌉₊ : ℕ):ℝ)*exp 1
  have ha := ((A.pilot_tail p).const_mul c).add ((A.rapid (p+1)).const_mul d)
  rw [mul_zero,mul_zero,add_zero] at ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha
    (Eventually.of_forall fun s ↦ mul_nonneg (by positivity) (A.bound_nn R Y s))
    (Eventually.of_forall fun s ↦ ?_)
  have he : (Fintype.card (Index (A.bits R s)):ℝ) ≤
      (A.uses s:ℝ)*((∑ i,⌈R i⌉₊ : ℕ):ℝ) := by exact_mod_cast count_bits R (A.uses s)
  have hn := A.plan.error_nn s
  dsimp only [c,d,bound,Net.trainedBound]
  rw [mul_add,pow_succ,show Fintype.card (A.net s).P.Visible = Fintype.card A.U.P.Visible from rfl]
  refine add_le_add (le_of_eq (by ring)) ?_
  change (A.uses s:ℝ)^p * (Fintype.card (Index (A.bits R s)) * (exp 1*A.plan.error s)) ≤ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
    (mul_nonneg (exp_pos 1).le hn)) (by positivity : 0 ≤ (A.uses s:ℝ)^p)).trans_eq ?_
  ring

theorem learn_rapid (p : ℕ) :
    Tendsto (fun s ↦ (A.symbolsSent R s Y:ℝ)^p*A.bound R s Y) atTop (𝓝 0) := by
  have he := (A.extra_error R Y p).const_mul ((2:ℝ)^p)
  rw [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun s ↦ mul_nonneg (by positivity) (A.bound_nn R Y s)) ?_
  filter_upwards [A.twice R Y] with s hs
  have ht : (A.symbolsSent R s Y:ℝ) ≤ 2*(A.uses s:ℝ) := by exact_mod_cast hs
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht p) (A.bound_nn R Y s)

end MAC.Family
end
end Capacity

