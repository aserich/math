module

public import Capacity.Plan

/-! The reliability bound goes to zero faster than any reciprocal
power of the number of batches. -/
@[expose] public section
namespace Capacity
open Filter Real
open scoped Topology
noncomputable section

theorem power_gap (a : ℕ) : ∀ᶠ s : ℕ in atTop,a*2^s+s ≤ 15^s := by
  filter_upwards [eventually_ge_atTop (a+1)] with s hs
  have he := Nat.lt_two_pow_self (n:=s)
  calc
    _ ≤ (a+1)*2^s := by rw [add_mul,one_mul];omega
    _ ≤ (2^s)*(2^s) := Nat.mul_le_mul_right _ (hs.trans he.le)
    _ ≤ _ := by rw [← mul_pow];exact Nat.pow_le_pow_left (by decide) _

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Layout ι)
def factor := (P.resolution+2)*Fintype.card P.Alphabet+1
def coeff := exp 1 * (P.factor:ℝ)^P.dimension * P.C/256
omit [DecidableEq ι] in
theorem C_nn : 0 ≤ P.C := Finset.sum_nonneg fun _ _ ↦ by positivity
theorem coeff_nn : 0 ≤ P.coeff := by
  have := P.C_nn
  unfold coeff
  positivity
end Layout

namespace Net
variable {ι : Type} [Fintype ι] [DecidableEq ι] (N : Net ι)

theorem denom_le : N.denominator+1 ≤ N.P.factor*Fintype.card N.Loc := by
  unfold denominator precision Layout.factor
  have hm := Nat.le_mul_of_pos_right (N.P.resolution+1) (Fintype.card_pos (α:=N.Loc))
  have hs : Fintype.card N.Loc+N.P.resolution+1 ≤ (N.P.resolution+2)*Fintype.card N.Loc :=
    by linarith
  linarith only [Nat.mul_le_mul_right (Fintype.card N.P.Alphabet) hs,
    Fintype.card_pos (α:=N.Loc)]

theorem error_nn (s : ℕ) : 0 ≤ N.errBound s := by
  have := N.P.C_nn
  have := tailZ_pos s
  unfold errBound targetBound
  positivity

theorem error_le (s : ℕ) :
    N.errBound s ≤ N.P.coeff*(Fintype.card N.Loc:ℝ)^(N.P.dimension+1)*
      (1/2:ℝ)^(15^s) := by
  unfold errBound targetBound
  have hd : (N.denominator:ℝ)+1 ≤ (N.P.factor:ℝ)*Fintype.card N.Loc := by
    exact_mod_cast N.denom_le
  have hn := N.P.C_nn
  have hz := tailZ_pos s
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hd N.P.dimension) (by positivity))
    (exp_pos 1).le).trans_eq ?_
  rw [mul_pow,pow_succ (Fintype.card N.Loc:ℝ)]
  unfold Layout.coeff tailZ
  ring

end Net

namespace Plan
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Plan ι)

theorem error_nn (s : ℕ) : 0 ≤ A.error s := (A.net s).error_nn _

omit [DecidableEq ι] in
theorem gap_le (d : ℕ) :
    ∀ᶠ s in atTop,(A.size s:ℝ)^d*(1/2:ℝ)^(15^s) ≤ (1/2:ℝ)^s := by
  filter_upwards [power_gap (A.overhead*d)] with s hs
  have hu : (A.size s:ℝ) ≤ 2^(A.overhead*2^s) := by exact_mod_cast A.size_high s
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu d)
    (by positivity : 0 ≤ (1/2:ℝ)^(15^s))).trans ?_
  have he : A.overhead*2^s*d+s ≤ 15^s := by rwa [mul_right_comm]
  rw [← pow_mul,one_div,inv_pow,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    inv_mul_eq_div,le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ (by norm_num) he

theorem reliable (p : ℕ) :
    Tendsto (fun s ↦ (A.size s:ℝ)^p*A.error s) atTop (𝓝 0) := by
  have hv : Tendsto (fun s : ℕ ↦ A.P.coeff*(1/2:ℝ)^s) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul A.P.coeff
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall fun s ↦ mul_nonneg (by positivity) (A.error_nn s)) ?_
  filter_upwards [A.gap_le (p+(A.P.dimension+1))] with s hs
  refine (mul_le_mul_of_nonneg_left ((A.net s).error_le s)
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (A.size s)) p)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs A.P.coeff_nn)
  change (A.size s:ℝ)^p*(A.P.coeff*(A.size s:ℝ)^(A.P.dimension+1)*
    (1/2:ℝ)^(15^s)) = _
  rw [pow_add _ p]
  ring

theorem vanishes : Tendsto A.error atTop (𝓝 0) := by simpa using A.reliable 0

end Plan
end
end Capacity

