-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import RowMove

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Bulk

open Fusion Cavity
attribute [local instance] carrierMeasurable carrierBorel

variable {p l L N : ℕ} [NeZero N]

abbrev Points (L N : ℕ) := Sigma (RootPath (Place L N))

def points (L N : ℕ) [NeZero N] (s : ℝ≥0) : Measure (Points L N) :=
  compoundRootLaw ((weights L).prod (finiteUniform (Fin N))) s

instance points_prob (L N : ℕ) [NeZero N] (s : ℝ≥0) : IsProbabilityMeasure (points L N s) := by
  unfold points; infer_instance

def decorate (u : Kind L → ℝ) (z : Points L N) :=
  located u (rootArray z.1 z.2)

lemma census (L N : ℕ) [NeZero N] (s : ℝ≥0) :
    Integrable (fun z => (z.1:ℝ)) (points L N s) ∧ (∫ z, (z.1:ℝ) ∂points L N s) = (s:ℝ) := by
  let μ := (weights L).prod (finiteUniform (Fin N))
  let f := fun (n : ℕ) (_ : RootPath (Place L N) n) => (n:ℝ)
  have hm (n : ℕ) : Measurable (f n) := measurable_const
  have hi := familyLaw_integrable_bound (poissonMeasure s) (fun n => rootLaw n (fun _ => μ))
    f hm (poisson_integrable_count s) (by intro n x; exact (abs_of_nonneg (Nat.cast_nonneg n)).le)
  refine ⟨hi,?_⟩
  have he := integral_familyLaw _ _ f hm hi
  simp only [f, integral_const,probReal_univ,one_smul,poisson_mean] at he
  exact he

omit [NeZero N] in
lemma points_meas {A : Type} [MeasurableSpace A] (g : Points L N → A) : Measurable g :=
  measurable_sigmaUncurry (f := fun l y => g ⟨l,y⟩) (fun _ => measurable_of_countable _)

lemma points_int (s : ℝ≥0) {g : Points L N → ℝ} {C D : ℝ}
    (h : ∀ z, |g z| ≤ C + D*z.1) : Integrable g (points L N s) := by
  refine ((integrable_const C).add ((census L N s).1.const_mul D)).mono'
    (points_meas _).aestronglyMeasurable (ae_of_all _ ?_)
  intro z
  rw [Real.norm_eq_abs]
  exact h z

def load (f : Decor L N → ℝ) (u : Kind L → ℝ) (s : ℝ≥0) :=
  ∫ z, f (decorate u z) ∂points L N s

lemma free_int (F : Table κ p) (r s : ℝ≥0) (u : Kind L → ℝ) :
    Integrable (fun z => averagedFree (decorate u z) F r) (points L N s) := by
  apply points_int _ (C := |graphMean F r N|) (D := 1)
  intro z
  rw [one_mul]
  exact average_row _ _ _ _ _

lemma lift_int (F : Table κ p) (r s : ℝ≥0) (u : Kind L → ℝ) :
    Integrable (fun z => averagedFree (decorate u z).lift F r) (points L N s) := by
  apply points_int _ (C := |graphMean F r (N+1)|) (D := 1)
  intro z
  rw [one_mul]
  unfold decorate located
  rw [lift_row]
  exact average_row _ _ _ _ _

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
