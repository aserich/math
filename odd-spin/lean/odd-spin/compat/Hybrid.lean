-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ContactRobust

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


/-!
Independent root marks need not have the same law. A single slot can
be chosen deterministically from the dense set of finite marks on all
off-site inputs. No evenness or factorization is required here.
-/

variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {p : ℕ} (f : (Fin (p+1) → X) → ℝ)
    (hf : Continuous f) {B : ℝ} (hb : ∀ a, |f a| ≤ B)

def row (j : Fin (p+1)) (a : Fin p → X) (x : X) : ℝ :=
  f (j.insertNth (α := fun _ => X) x a)

def site (μ : Measure X) (j : Fin (p+1)) (a : Fin p → X) : ℝ :=
  ∫ x, row f j a x ∂μ

include hf hb in
lemma site_continuous (μ : Measure X) [IsProbabilityMeasure μ] (j : Fin (p+1)) :
    Continuous (site f μ j) := by
  rw [continuous_iff_continuousAt]
  intro a
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · refine Eventually.of_forall fun v => Continuous.aestronglyMeasurable ?_
    exact hf.comp (Continuous.finInsertNth (A := fun _ => X) j continuous_id continuous_const)
  · exact Eventually.of_forall fun _ => ae_of_all _ fun _ =>
      by rw [Real.norm_eq_abs]; exact hb _
  · exact integrable_const _
  · apply ae_of_all
    intro x
    exact (hf.comp (Continuous.finInsertNth (A := fun _ => X) j
      (continuous_const (y := x)) continuous_id)).tendsto a

include hf hb in
lemma integral_slice (μ : Fin (p+1) → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (j : Fin (p+1)) :
    (∫ x, f x ∂Measure.pi μ) =
    ∫ a, site f (μ j) j a ∂Measure.pi (fun i => μ (j.succAbove i)) := by
  let G : X × (Fin p → X) → ℝ := fun z => row f j z.2 z.1
  have hc : Continuous G :=
    hf.comp (Continuous.finInsertNth (A := fun _ => X) j continuous_fst continuous_snd)
  have hi : Integrable G ((μ j).prod (Measure.pi fun i => μ (j.succAbove i))) :=
    Integrable.of_bound hc.aestronglyMeasurable B
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact hb _)
  rw [← ((measurePreserving_piFinSuccAbove μ j).symm).integral_comp']
  exact integral_prod_symm G hi

def mix (μ ν : Measure X) (k : ℕ) (j : Fin (p+1)) : Measure X :=
  if j.val < k then μ else ν

instance mix_prob (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k : ℕ) (j : Fin (p+1)) : IsProbabilityMeasure (mix μ ν k j) := by
  unfold mix
  split_ifs <;> infer_instance

include hf hb in
theorem discrete_secant (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : Set X} (hD : Dense D) (A : ℝ)
    (h : ∀ j a, (∀ i, a i ∈ D) → site f μ j a - site f ν j a ≤ A) :
    (∫ x, f x ∂Measure.pi (fun _ => μ)) - (∫ x, f x ∂Measure.pi (fun _ => ν))
      ≤ (p+1:ℝ)*A := by
  let g : ℕ → ℝ := fun k => ∫ x, f x ∂Measure.pi (mix μ ν k)
  have hs : ∀ k ∈ Finset.range (p+1), g (k+1) - g k ≤ A := by
    intro k hk
    let j : Fin (p+1) := ⟨k,Finset.mem_range.mp hk⟩
    have hh : ∀ a, site f μ j a - site f ν j a ≤ A := by
      let S := (Set.univ : Set (Fin p)).pi (fun _ => D)
      have hd : Dense S := dense_pi univ (fun _ _ => hD)
      have hc := (site_continuous f hf hb μ j).sub (site_continuous f hf hb ν j)
      exact fun a => closure_minimal (s := S) (t := {a | site f μ j a - site f ν j a ≤ A})
        (fun v hv => h j v (fun i => hv i (mem_univ i)))
        (isClosed_le hc continuous_const) (hd a)
    let ξ := Measure.pi (fun i => mix μ ν k (j.succAbove i))
    have hm : (fun i => mix μ ν (k+1) (j.succAbove i)) =
        (fun i => mix μ ν k (j.succAbove i)) := by
      funext i
      have hn : (j.succAbove i).val ≠ k := fun he => j.succAbove_ne i (Fin.ext he)
      unfold mix
      split_ifs <;> first | rfl | omega
    have h1 : mix μ ν (k+1) j = μ := ite_eq_left (Nat.lt_succ_self k)
    have h2 : mix μ ν k j = ν := ite_eq_right (Nat.lt_irrefl k)
    have hi (ξ' : Measure X) [IsProbabilityMeasure ξ'] :
        Integrable (site f ξ' j) ξ :=
      Integrable.of_bound (site_continuous f hf hb ξ' j).aestronglyMeasurable B
        (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact abs_integral_le_bound fun _ => hb _)
    change (∫ x, f x ∂Measure.pi (mix μ ν (k+1))) -
      (∫ x, f x ∂Measure.pi (mix μ ν k)) ≤ A
    rw [integral_slice f hf hb _ j,integral_slice f hf hb (mix μ ν k) j,hm,h1,h2]
    rw [← integral_sub (hi μ) (hi ν)]
    simpa using integral_mono ((hi μ).sub (hi ν)) (integrable_const A) hh
  have he : mix (p := p) μ ν (p+1) = fun _ => μ := funext fun i => ite_eq_left i.isLt
  have hz : mix (p := p) μ ν 0 = fun _ => ν := funext fun i => ite_eq_right (Nat.not_lt_zero i.val)
  have ht := Finset.sum_le_sum hs
  rw [Finset.sum_range_sub] at ht
  simpa only [g,he,hz,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one] using ht

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
