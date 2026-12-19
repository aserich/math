-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Question

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Cavity

open Fusion Counts
attribute [local instance] carrierMeasurable carrierBorel

variable {J I A : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] [Fintype A]

lemma sum_shift (e : J ≃ I) (P : A → ℝ) (F : (I → A) → ℝ) :
    (∑ z : J → A, (∏ i,P (z i)) * F (z ∘ e.symm)) =
    ∑ z : I → A, (∏ i,P (z i)) * F z := by
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl A))
  intro z
  rw [← e.prod_comp (fun i => P ((e.arrowCongr (Equiv.refl A)) z i))]
  simp only [Equiv.arrowCongr_apply,Function.comp_apply, Equiv.refl_apply,Equiv.symm_apply_apply]
  rfl

lemma pi_shift (e : J ≃ I) (P : FiniteLaw A) (F : (I → A) → ℝ) :
    (FiniteLaw.pi (fun _ : J => P)).expect (fun z => F (z ∘ e.symm)) =
      (FiniteLaw.pi (fun _ : I => P)).expect F := sum_shift _ _ _

lemma uniform_shift [Nonempty A] (e : J ≃ I) (F : (I → A) → ℝ) :
    (FiniteLaw.uniform : FiniteLaw (J → A)).expect (fun z => F (z ∘ e.symm)) =
      FiniteLaw.uniform.expect F := by
  simpa only [FiniteLaw.pi_uniform] using pi_shift e FiniteLaw.uniform F

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

lemma uniforms (σ : Site N → ι → Spin) (g : (J → ι → Spin) → ℝ) :
    (FiniteLaw.uniform : FiniteLaw (J → Site N)).expect
      (fun z => g (fun j => σ (z j))) =
    ∑ x, (∏ j, Pattern.empirical σ (x j)) * g x := by
  let e := (Fintype.equivFin J).symm
  rw [← uniform_shift e,← sum_shift e]
  exact Pattern.uniform_patterns σ _ (fun x => g (x ∘ e.symm))

lemma many_patterns (P Q : (ι → Bool) → ℝ) (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (hp : ∑ x, P x = 1) (hq : ∑ x, Q x = 1)
    (g : (J → ι → Spin) → ℝ) (h : ∀ x, |g x| ≤ 1) :
    |(∑ x, (∏ j, P (x j))*g x) - ∑ x, (∏ j, Q (x j))*g x| ≤
      (Fintype.card J:ℝ) * ∑ B ∈ Finset.univ.erase ∅, |Pattern.moment P B - Pattern.moment Q B| := by
  let e := (Fintype.equivFin J).symm
  rw [← sum_shift e P,← sum_shift e Q]
  exact Pattern.pattern_replacement P Q hP hQ hp hq _ _ (fun _ => h _)

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
