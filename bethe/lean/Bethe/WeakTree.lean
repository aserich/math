module
public import Bethe.BoundaryTest
public import Bethe.TreeTheorem

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Ball

/-- Bounded continuous real tests of the ordinary unnumbered marked
ball of radius r. Nearby roots have a parent-preserving isomorphism
with small discrepancies in every real mark. -/
structure BallTest (r : ℕ) (C : ℝ) (F : ∀ T : Tree, T.V → ℝ) : Prop where
  bound : ∀ T v, |F T v| ≤ C
  meas : ∀ T, Measurable (F T)
  cont : ∀ T v, ∀ ε > 0, ∃ δ > 0, ∀ S u, Ball.Close r δ v u → |F T v - F S u| < ε

def Weak (T : Tree) (U : ℕ → Tree) :=
  ∀ (r : ℕ) (C : ℝ) (F : ∀ A : Tree, A.V → ℝ), BallTest r C F →
    Tendsto (fun n => ∫ v, F (U n) v ∂(U n).μ) atTop (𝓝 (∫ v, F T v ∂T.μ))

namespace Ball
variable {T S : Tree} {v : T.V} {u : S.V} {a b : Option ℕ}
  {R R' : ℝ → ℝ → Prop} {P : Paint} {r k : ℕ} {W δ ε : ℝ}

variable {A : Finset ℝ} {a₁ a₂ : ℝ}

variable {f : ℕ → ℝ} {U : ℕ → Tree}

theorem smooth_test (A : Finset ℝ) (r n : ℕ) (hf : ∀ i, |f i| ≤ 1) :
    BallTest (r+1) 1 (smooth A r n f) where
  bound T v := by
    rw [smooth,abs_mul,abs_of_nonneg (cutoff_unit _ _ _ _).1]
    exact (mul_le_of_le_one_right (cutoff_unit _ _ _ _).1 (hf _)).trans (cutoff_unit _ _ _ _).2
  meas T := (measurable_const.min (measurable_const.mul (space_meas A T r))).mul
    (meas_discrete f (T.mcode (thresholds A) r))
  cont T v ε he := by
    let δ := ε/(2*n+1 : ℝ)
    have hδ : 0 < δ := by unfold δ;positivity
    refine ⟨δ,hδ,fun S u h => (smooth_close n hδ h hf).trans_lt ?_⟩
    exact (mul_lt_mul_of_pos_right (lt_add_one (2*n:ℝ)) hδ).trans_eq
      (mul_div_cancel₀ _ (by positivity))

def sm (A : Finset ℝ) (r : ℕ) (f : ℕ → ℝ) (n : ℕ) (T : Tree) :=
  ∫ v, smooth A r n f T v ∂T.μ

theorem sm_limit (hA : ∀ t ∈ A, t ∉ singular T) (r : ℕ) (hf : ∀ i, |f i| ≤ 1) :
    Tendsto (fun n => sm A r f n T) atTop (𝓝 (T.test (thresholds A) r f)) := by
  refine tendsto_integral_of_dominated_convergence (μ:=T.μ) (F:=fun n => smooth A r n f T)
    (fun _ => 1) (fun n => ((smooth_test A r n hf).meas T).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun v => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact (smooth_test A r n hf).bound T v
  filter_upwards [space_pos hA r] with v hv
  obtain ⟨k,hk⟩ := exists_nat_gt (1/space A T r v)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  have hp := (div_lt_iff₀ hv).mp (hk.trans_le (Nat.cast_le.mpr hn))
  simp [smooth,cutoff,min_eq_left hp.le]

theorem one_bounded : ∀ _ : ℕ, |(1:ℝ)| ≤ 1 := fun _ => by simp

theorem sm_gap (T : Tree) (A : Finset ℝ) (r n : ℕ) (hf : ∀ i, |f i| ≤ 1) :
    |T.test (thresholds A) r f - sm A r f n T| ≤ 1 - sm A r (fun _ => 1) n T := by
  have hm := smooth_test A r n hf
  have hg := smooth_test A r n one_bounded
  have hi := int_bound (μ:=T.μ) (meas_discrete f (T.mcode (thresholds A) r)) (fun v => hf _)
  have hj := int_bound (μ:=T.μ) (hm.meas T) (hm.bound T)
  have hk := int_bound (μ:=T.μ) (hg.meas T) (hg.bound T)
  unfold test sm
  have hi1 : (1:ℝ) = ∫ _ : T.V, (1:ℝ) ∂T.μ := by simp
  rw [← integral_sub hi hj]
  conv_rhs => lhs;rw [hi1]
  rw [← integral_sub (integrable_const _) hk]
  refine abs_integral_le_integral_abs.trans (integral_mono (hi.sub hj).abs
    ((integrable_const _).sub hk) ?_)
  intro v
  change |f _ - smooth A r n f T v| ≤ 1 - smooth A r n (fun _ => 1) T v
  simp only [smooth,mul_one,← one_sub_mul,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (cutoff_unit A r n v).2)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (cutoff_unit _ _ _ _).2) (hf _)

end Ball
end
end Bethe.Tree
