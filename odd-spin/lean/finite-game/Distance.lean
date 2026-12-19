import Martingale

namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Ground

open Counts

variable {α : Type} [Fintype α] {G : List α → ℝ} {B : ℝ}

lemma sample_lip (P : FiniteLaw α) (h : Lips G 1) (k l : ℕ) :
    |sampling P k G - sampling P l G| ≤ 1 * |(k:ℝ)-l| := by
  apply nat_lipschitz_of_step (f := fun m => sampling P m G) zero_le_one _ k l
  intro n
  rw [sampling,← P.expect_const (sampling P n G),← FiniteLaw.expect_sub]
  refine FiniteLaw.abs_expect_le _ ?_
  intro a
  rw [← samp_sub]
  exact samp_bound _ _ (fun ys _ => h a ys)

def distance (G : List α → ℝ) (z : ℝ) (xs : List α) := |G xs-z|

omit [Fintype α] in
lemma dist_lips (h : Lips G 1) (z : ℝ) : Lips (distance G z) 1 := by
  intro a xs
  unfold distance
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact h _ _

lemma floor_err (m : ℝ≥0) (P : FiniteLaw α) (h : Lips G 1) :
    |randomLength m P G - sampling P ⌊(m:ℝ)⌋₊ G| ≤ √(m:ℝ)+1 := by
  have hh := expected_gap m _ zero_le_one (sample_lip P h) ⌊(m:ℝ)⌋₊
  rw [one_mul,one_mul,abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le m.coe_nonneg))] at hh
  exact hh.trans (by linarith [Nat.lt_floor_add_one (m:ℝ)])

lemma fixed_dist (m : ℝ≥0) (P : FiniteLaw α) (h : Regular G 1) (z : ℝ) :
    sampling P ⌊(m:ℝ)⌋₊ (distance G z) ≤
      2*√(m:ℝ) + 1 + |randomLength m P G-z| := by
  let k := ⌊(m:ℝ)⌋₊
  let v := sampling P k G
  refine (sample_mono P k (H := fun xs => |G xs - v| + |v-z|)
    (fun _ => abs_sub_le _ v z)).trans ?_
  rw [samp_add,samp_const]
  have hh := (sample_dev P k (changes h)).trans (Real.sqrt_le_sqrt (Nat.floor_le m.coe_nonneg))
  have hr : |v-randomLength m P G| ≤ √(m:ℝ)+1 := by
    rw [abs_sub_comm]
    exact floor_err m P h.cost
  change sampling P k (fun xs => |G xs - v|) ≤ _ at hh
  linarith [abs_sub_le v (randomLength m P G) z]

lemma poisson_dist (m : ℝ≥0) (P : FiniteLaw α) (h : Regular G 1) (z : ℝ) :
    randomLength m P (distance G z) ≤
      3*√(m:ℝ) + 2 + |randomLength m P G-z| := by
  linarith [(abs_le.mp (floor_err m P (dist_lips h.cost z))).2,fixed_dist m P h z]

lemma sample_nonneg (P : FiniteLaw α) (k : ℕ) (G : List α → ℝ) (z : ℝ) :
    0 ≤ sampling P k (distance G z) := by
  rw [← samp_const P k 0]
  exact sample_mono P k fun _ => abs_nonneg _

end Ground

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
