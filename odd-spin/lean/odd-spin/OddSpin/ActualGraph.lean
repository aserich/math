module
public import Bridge
public import OddSpin.PressureBridge

@[expose] public section
open MeasureTheory Filter Topology ProbabilityTheory
open OAI.DilutedSpinGlass OAI.DilutedSpinGlass.UniversalDictionary.Flexible
open scoped NNReal
namespace OddSpin.Link
noncomputable section
open OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement


/-! # The same random graph in both projects

In particular this identifies the actual finite pressures, not just
two versions of an equality between variational values. The conventions
for the two Boolean labels are reversed. -/

open Physical
variable {p N k : ℕ}

def opposite : Bool ≃ Spin :=
  ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩

lemma sign_eq (s : Bool) : spin (opposite s) = OneStep.sign s := by cases s <;> rfl

def draws (p N k : ℕ) : (Fin k → Bond p N) ≃
    (Fin k → Spin) × (Fin k → Fin p → Fin N) :=
  (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Bool)
    (fun _ => Fin p → Fin N)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) opposite) (Equiv.refl _))

def sample (p : ℕ) (β : ℝ) (e : Spin) :=
  OddLower.sample p (if e then β else -β)

lemma sample_val (β : ℝ) (e : Bool) (s : Fin p → Bool) :
    (sample p β (opposite e)).1 (opposite ∘ s) =
      β * (OneStep.sign e * ∏ i, OneStep.sign (s i)) := by
  have hh : (if opposite e then β else -β) = β * OneStep.sign e := by
    cases e <;> simp [opposite,OneStep.sign]
  simp only [sample,OddLower.sample,Function.comp_apply,sign_eq,hh,mul_assoc]

lemma actual_partition (E : Fin k → Bond p N) (β : ℝ) :
    logZ β E = logPartition (fun j => sample p β ((draws p N k E).1 j))
      (fun _ => 0) (draws p N k E).2 := by
  unfold logZ logPartition
  refine congrArg Real.log (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) opposite)
    _ _ (fun s => congrArg Real.exp ?_))
  rw [logWeight,Finset.mul_sum]
  simp only [zero_mul,Finset.sum_const_zero,add_zero]
  exact Finset.sum_congr rfl fun j _ =>
    (sample_val β (E j).1 (fun i => s ((E j).2 i))).symm

lemma actual_count (d : ℝ≥0) (β : ℝ) (N k : ℕ) :
    expectedLogZ (p+1) N k β =
      ∫ a : Fin k → InteractionSample (p+1), indexMean N a
        ∂Measure.pi (fun _ => (OddLower.model (p+1) d β).disorder.toMeasure) := by
  have he : (OddLower.model (p+1) d β).disorder.toMeasure =
      (FiniteLaw.uniform.asProbability (sample (p+1) β)).toMeasure :=
    atom_pair (sample (p+1) β)
  simp_rw [he]
  rw [FiniteLaw.integral_pi_asProbability,FiniteLaw.pi_uniform,FiniteLaw.expect_uniform]
  unfold expectedLogZ indexMean
  let hu := draws (p+1) N k
  rw [Fintype.card_congr hu,Fintype.card_prod,
    Fintype.sum_equiv hu (logZ β) (fun z => logPartition (fun j => sample (p+1) β (z.1 j))
      (fun _ => 0) z.2) (fun E => actual_partition E β),Fintype.sum_prod_type]
  simp only [Nat.cast_mul,div_eq_mul_inv,← Finset.sum_mul,mul_inv_rev]
  ring

theorem actual_pressure (p N : ℕ) (d : ℝ≥0) (β : ℝ) :
    counting (p+1) d β N = OAI.DilutedSpinGlass.pressure (OddLower.model (p+1) d β) N := by
  let M := OddLower.model (p+1) d β
  have hx (k : ℕ) (a : Fin k → InteractionSample (p+1)) :
      (∫ y : Fin N → ℝ, ((∑ i : Fin k → Fin (p+1) → Fin N, logPartition a y i) /
        (Fintype.card (Fin k → Fin (p+1) → Fin N) : ℝ))
        ∂Measure.pi (fun _ => M.field.toMeasure)) = indexMean N a := field_zero N _
  unfold M at hx
  unfold counting OAI.DilutedSpinGlass.pressure
  rw [Real.toNNReal_coe]
  simp_rw [hx,actual_count (p:=p) d β]
  rfl


end
end OddSpin.Link
