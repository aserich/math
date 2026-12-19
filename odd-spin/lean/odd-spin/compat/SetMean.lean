-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Samples

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Counts

variable {α : Type} [Fintype α] [DecidableEq α]

def retainedSet (r : ℝ) (xs : List α) : (Finset α → ℝ) →ₗ[ℝ] ℝ where
  toFun G := retain r xs (fun ys => G ys.toFinset)
  map_add' _ _ := retention_add _ _ _ _
  map_smul' _ _ := retention_mul _ _ _ _

lemma finiteSets_int (r : ℝ≥0) (P : FiniteLaw α) (G : Finset α → ℝ) :
    Integrable (fun k => sampling P k (fun xs => G xs.toFinset)) (poissonMeasure r) :=
  Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (∑ X, |G X|)
    (ae_of_all _ fun k => by
      rw [Real.norm_eq_abs]
      exact samp_bound _ _ fun xs _ => Finset.single_le_sum (fun X _ => abs_nonneg (G X))
        (Finset.mem_univ xs.toFinset))

def occupied (r : ℝ≥0) (P : FiniteLaw α) : (Finset α → ℝ) →ₗ[ℝ] ℝ where
  toFun G := randomLength r P (fun xs => G xs.toFinset)
  map_add' G H := by
    change (∫ k, sampling P k (fun xs => G xs.toFinset + H xs.toFinset) ∂poissonMeasure r) = _
    simp_rw [samp_add]
    exact integral_add (finiteSets_int r P G) (finiteSets_int r P H)
  map_smul' c G := by
    change (∫ k, sampling P k (fun xs => c * G xs.toFinset) ∂poissonMeasure r) = _
    simp_rw [samp_mul]
    exact integral_const_mul _ _

def contained (A : Finset α) (X : Finset α) : ℝ := if X ⊆ A then 1 else 0
def exactSet (A : Finset α) (X : Finset α) : ℝ := if X=A then 1 else 0

omit [Fintype α] in
lemma down_sum (A : Finset α) : ∑ X ∈ A.powerset, exactSet X = contained A := by
  ext s
  rw [Finset.sum_apply]
  unfold exactSet contained
  simp only [Finset.sum_ite_eq, Finset.mem_powerset]

lemma down_determines (P Q : (Finset α → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ A, P (contained A) = Q (contained A)) : P = Q := by
  have he (A : Finset α) : P (exactSet A) = Q (exactSet A) := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      have hat := h A
      rw [← down_sum,map_sum,map_sum] at hat
      have ha : A ∈ A.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
      rw [← Finset.sum_erase_add _ _ ha,← Finset.sum_erase_add _
        (fun x => Q (exactSet x)) ha] at hat
      have hb : ∑ X ∈ A.powerset.erase A, P (exactSet X) =
          ∑ X ∈ A.powerset.erase A, Q (exactSet X) := by
        apply Finset.sum_congr rfl
        intro X hx
        have h0 := Finset.mem_erase.mp hx
        exact ih X (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.mem_powerset.mp h0.2,h0.1⟩)
      rw [hb] at hat
      exact add_left_cancel hat
  apply LinearMap.ext
  intro G
  have hg : G = ∑ A, G A • exactSet A := by
    ext X
    simp [Finset.sum_apply,exactSet]
  rw [hg,map_sum,map_sum]
  exact Finset.sum_congr rfl fun A _ => by rw [map_smul,map_smul,he]

end Counts

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
