module
public import Bethe.GWPrefix

@[expose] public section
namespace Bethe.GW.Orchard
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {A : Type} [MeasurableSpace A] {μ ν : Measure (Orchard A)} {d n m : ℕ}

theorem slice_mono [IsProbabilityMeasure μ] (hd : d ≤ n)
    (he : μ.map (slice n) = ν.map (slice n)) :
    μ.map (slice d) = ν.map (slice d) :=
  same_slice (fun _ hi => same_marginal (hi.trans hd) he)

theorem slice_zero (he : μ.map (fun x => x []) = ν.map (fun x => x [])) :
    μ.map (slice 0) = ν.map (slice 0) := by
  let f (z : A) : Orchard A := fun _ => z
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_id
  have ht : slice (A:=A) 0 = f ∘ (fun x => x []) := by
    funext x l
    cases l with
    | nil => exact slice_head x 0
    | cons i l => simp [slice,pin,f]
  rw [ht,← Measure.map_map hf (measurable_pi_apply []),← Measure.map_map hf
    (measurable_pi_apply []),he]

theorem stable {P : ℕ → Measure (Orchard A)} [∀ n, IsProbabilityMeasure (P n)]
    (hp : ∀ i, (P (i+1)).map (slice i) = (P i).map (slice i)) (hn : d ≤ n) :
    (P n).map (slice d) = (P d).map (slice d) := by
  induction hn with
  | refl => rfl
  | @step n hn ih => exact (slice_mono hn (hp n)).trans ih

variable [TopologicalSpace A] [SecondCountableTopology A]
    [TopologicalSpace.IsCompletelyPseudoMetrizableSpace A] [BorelSpace A]

/-- Exact extension from agreement through each finite generation.
A generation need not have bounded size. -/
theorem extend (P : ℕ → Measure (Orchard A)) [∀ n, IsProbabilityMeasure (P n)]
    (hp : ∀ i, (P (i+1)).map (slice i) = (P i).map (slice i)) :
    ∃ μ : Measure (Orchard A), IsProbabilityMeasure μ ∧ ∀ d, μ.map (slice d) = (P d).map (slice d) := by
  let R (I : Finset Addr) := marginal (P (I.sup List.length)) I
  have hr (I : Finset Addr) (n : ℕ) (hn : I.sup List.length ≤ n) :
      marginal (P n) I = R I := same_marginal le_rfl (stable hp hn)
  have hc : IsProjectiveMeasureFamily (α:=fun _ : Addr => A) R := by
    intro I J hj
    rw [← hr J _ (Finset.sup_mono hj)]
    unfold R marginal
    rw [Measure.map_map (Finset.measurable_restrict₂ hj) I.measurable_restrict,
      Finset.restrict₂_comp_restrict]
  let _ : ∀ I, IsProbabilityMeasure (R I) := fun I => inferInstanceAs
    (IsProbabilityMeasure (marginal (P (I.sup List.length)) I))
  refine ⟨projectiveLimit R hc,inferInstance,fun d => same_slice ?_⟩
  intro I hi
  exact ((isProjectiveLimit_projectiveLimit hc) I).trans (hr I d hi).symm

end
end Bethe.GW.Orchard
