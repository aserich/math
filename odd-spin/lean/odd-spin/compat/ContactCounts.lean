-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ContactTrees
public import OAI.Probability.DilutedSpin.Main

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false


/-!
First moment of the count selected by a single coordinate, including
the two other independent sources of disorder in the root law.
-/

section
variable {Y X I : Type} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I] {M : ℕ}

noncomputable def counter (g : I → ℝ) (n : ℕ) (y : RootPath I n) : ℝ :=
  ∑ i, g (rootArray n y i)

omit [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I] in
lemma counter_bound {g : I → ℝ} (hg : ∀ i, |g i| ≤ 1) (n : ℕ) (y : RootPath I n) :
    |counter g n y| ≤ (n:ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ => hg (rootArray n y i))

theorem count_mean
    (ξ : Fin M → Measure Y) [∀ i, IsProbabilityMeasure (ξ i)]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure I) [IsProbabilityMeasure ν]
    (r s : ℝ≥0) (g : I → ℝ) (hg : ∀ i, |g i| ≤ 1) :
    let count := fun z : FullRootState Y X I M => counter g z.2.2.1 z.2.2.2
    Integrable count (fullRootLaw ξ μ ν r s) ∧
    (∫ z, count z ∂fullRootLaw ξ μ ν r s) = (s:ℝ)*∫ i, g i ∂ν := by
  let F : RootPath Y M → (k : ℕ) → RootPath X k → (n : ℕ) → RootPath I n → ℝ :=
    fun _ _ _ n y => counter g n y
  have hm (k n : ℕ) : Measurable (fun z : (RootPath Y M × RootPath X k) × RootPath I n =>
      F z.1.1 k z.1.2 n z.2) :=
    (measurable_of_countable (counter g n)).comp measurable_snd
  have hb (h : RootPath Y M) (k : ℕ) (x : RootPath X k) (n : ℕ) (y : RootPath I n) :
      |F h k x n y| ≤ 1+0*(k:ℝ)^2+1*(n:ℝ)^2 := by
    refine (counter_bound hg n y).trans ?_
    nlinarith [sq_nonneg ((n:ℝ)-1/2)]
  have hi : Integrable g ν := Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable 1
    (ae_of_all _ (fun i => by simpa only [Real.norm_eq_abs] using hg i))
  refine ⟨fullRoot_integrable_quadratic ξ μ ν r s (F := F) hm hb,?_⟩
  change (∫ z, packRoot F z ∂fullRootLaw ξ μ ν r s) = _
  rw [integral_fullRootLaw_counts ξ μ ν r s (F := F) hm hb]
  simp only [F,counter,integral_const,probReal_univ,one_smul,integral_rootArray_sum ν g hi]
  rw [integral_mul_const,poisson_mean]
end

noncomputable def indicator {L N : ℕ} (j : Kind L) (i : Labels L (Site N)) : ℝ :=
  if i.1 = j then 1 else 0

noncomputable def selectedCount {L N : ℕ} (j : Kind L) (z : Roots L N) : ℝ :=
  counter (indicator j) z.2.2.1 z.2.2.2

theorem selectedCount_mean (M : Family) (L N : ℕ) (j : Kind L) :
    Integrable (selectedCount (N := N) j) (P M L N) ∧
    (∫ z, selectedCount j z ∂P M L N) = (weights L).real {j}*scoreScale N := by
  have h := count_mean (M.law L N) (M.labels L N) (markLaw (weights L) N)
    (M.rate L N) (scoreRate N) (indicator j) (by intro i; unfold indicator; split_ifs <;> simp)
  have he : (∫ i, indicator j i ∂markLaw (weights L) N) = (weights L).real {j} := by
    simpa only [indicator,markLaw,integral_const,probReal_univ,one_smul,mul_one] using
      integral_select_product (weights L) (siteLaw N) j (fun _ => 1)
        zero_le_one (by intro; simp)
  refine ⟨h.1,h.2.trans ?_⟩
  rw [he,mul_comm]
  rfl

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
