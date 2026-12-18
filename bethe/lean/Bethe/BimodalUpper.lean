module
public import Bethe.BimodalLaw

@[expose] public section
namespace Bethe.Bimodal
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open GW Excess
variable {W c w y : ℝ} (D : Data W) [D.Positive]

theorem constant_trial (hc : 0 < c) (hw : 0 ≤ w) (hy : Allowed c y) :
    site c 0 y - log (1+c) + D.mean/2 * bond c w y y ≤ gap D.limitTree c w := by
  let T := D.limitTree
  let X : T.V → ℝ := fun _ => y
  have hx : T.Trial c X := ⟨measurable_const,fun _ => hy⟩
  refine le_trans (le_of_eq ?_) (payoff_le hc hw D.finite_mean hx)
  have he (v : T.V) : localGain T c w X v =
      (site c 0 y - log (1+c)) + (T.degree v : ℝ) * (bond c w y y/2) := by
    unfold localGain X
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
    rfl
  change _ = ∫ v, localGain T c w X v ∂T.μ
  simp_rw [he]
  have hi : Integrable (fun v => (T.degree v:ℝ)) T.μ := D.finite_mean
  rw [integral_add (integrable_const _) (hi.mul_const _),integral_const,probReal_univ,one_smul,
    integral_mul_const,← D.mean_degree]
  unfold T;ring

theorem trial : witness ≤ gap law.limitTree 2 (43/30) := by
  have he := constant_trial law (by norm_num : (0:ℝ) < 2)
    (by norm_num : (0:ℝ) ≤ 43/30) allowed
  rw [mean,show (1:ℝ)+2=3 by norm_num,cost] at he
  unfold witness
  linarith only [link_gain,he]

theorem comparison (hw : (0:ℝ) ≤ 43/30) :
    witness ≤ (law.activity hw).limitTree.bethe 2 - (law.activity hw).limitTree.B₀ 2 ∧
    661/100000 < witness ∧
    law.multiplier 2 (43/30) = ENNReal.ofReal (1720/1729) ∧ law.multiplier 2 (43/30) < 1 := by
  rw [← law.activity_gap hw,Data.multiplier,offspring,
    ← ENNReal.ofReal_mul (theta_unit (by norm_num) hw).1,mul_comm,linear_comparison.1]
  exact ⟨trial,certified,rfl,by rw [← ENNReal.ofReal_one];exact
    (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr linear_comparison.2.1⟩

theorem witness_pos : 0 < gap law.limitTree 2 (43/30) :=
  lt_trans (by norm_num) (certified.trans_le trial)

theorem ordered (hw : (0:ℝ) ≤ 43/30) :
    ∃ ξ, (law.activity hw).R 2 ξ = ξ.μ ∧ ξ.μ ≠ quiet.μ ∧
      (law.activity hw).J 2 ξ = (law.activity hw).limitTree.bethe 2 + (law.activity hw).correction ∧
      (law.activity hw).alternatives 2 = ((law.activity hw).J 2 ξ : EReal) :=
  law.maximizing_nonzero hw (by norm_num) witness_pos

theorem strictly_before :
    law.thresholdWeight 2 < ENNReal.ofReal (43/30) ∧
    ENNReal.ofReal (43/30) < ENNReal.ofReal (13/9) := by
  rw [law.thresholdWeight_eq (by norm_num)]
  exact ⟨(Excess.strict (by norm_num) law.finite_mean (by norm_num)).mp witness_pos,
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<13/9)).mpr linear_comparison.2.2.2⟩

end
end Bethe.Bimodal
