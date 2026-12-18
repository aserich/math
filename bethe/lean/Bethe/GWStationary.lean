module
public import Bethe.GWGeneration

@[expose] public section
namespace Bethe.GW.Orchard
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {A E : Type} [MeasurableSpace A] [MeasurableSpace E]
    {μ ν : Measure (Orchard A)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (η : Measure E) [IsProbabilityMeasure η] (a : E → (ℕ → A) → A)

variable {η a}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem head_of_slice {d : ℕ} (h : μ.map (slice d) = ν.map (slice d)) :
    μ.map (fun x => x []) = ν.map (fun x => x []) := by
  have he : (fun x : Orchard A => x []) ∘ slice d = (fun x => x []) :=
    funext fun x => slice_head x d
  have he' := congrArg (Measure.map (fun x : Orchard A => x [])) h
  rwa [Measure.map_map (measurable_pi_apply _) (mslice d),
    Measure.map_map (measurable_pi_apply _) (mslice d),he] at he'

theorem recursive_unique
    (hm : MeasurePreserving (combine a) (η.prod (copies ℕ μ)) μ)
    (hn : MeasurePreserving (combine a) (η.prod (copies ℕ ν)) ν)
    (h : μ.map (fun x => x []) = ν.map (fun x => x []))
    (ha : Measurable (Function.uncurry a)) :
    μ = ν := by
  apply unique
  intro d
  induction d with
  | zero => exact slice_zero h
  | succ d ih =>
    have he := growing η ha (s:={μ:=μ}) (t:={μ:=ν}) ih
    simpa only [grow,hm.map_eq,hn.map_eq] using he

variable [TopologicalSpace A] [SecondCountableTopology A]
    [TopologicalSpace.IsCompletelyPseudoMetrizableSpace A] [BorelSpace A]

/-- If one generation preserves the chosen frontier law then that
law extends to a consistent process on the whole countable tree. -/
theorem stationary {α : Measure A} [IsProbabilityMeasure α]
    (ha : MeasurePreserving (Function.uncurry a) (η.prod (copies ℕ α)) α) :
    ∃ μ : Measure (Orchard A), ∃ _ : IsProbabilityMeasure μ,
      MeasurePreserving (fun x => x []) μ α ∧
        MeasurePreserving (combine a) (η.prod (copies ℕ μ)) μ := by
  let G := grow η ha.measurable
  let P (n : ℕ) := G^[n] ({μ:=copies Addr α} : Stream A)
  have he (n) : P (n+1) = G (P n) := Function.iterate_succ_apply' G n _
  have hb : (P 1).μ.map (fun x => x []) = (P 0).μ.map (fun x => x []) := by
    have hh := ha.comp ((MeasurePreserving.id η).prod (run (single α ([] : Addr)) ℕ))
    rw [show 1 = 0+1 from rfl,he]
    change ((η.prod (copies ℕ (copies Addr α))).map (combine a)).map (fun x => x []) =
      (copies Addr α).map (fun x => x [])
    rw [Measure.map_map (measurable_pi_apply []) (mcombine ha.measurable),
      (single α ([] : Addr)).map_eq]
    exact hh.map_eq
  have hs (d : ℕ) : (P (d+1)).μ.map (slice d) = (P d).μ.map (slice d) := by
    induction d with
    | zero => exact slice_zero hb
    | succ d ih =>
      rw [he (d+1),he d]
      rw [he d] at ih
      exact growing η ha.measurable (s:=G (P d)) (t:=P d) ih
  obtain ⟨ρ₀,hρ,hl⟩ := extend (fun n => (P n).μ) hs
  refine ⟨ρ₀,hρ,⟨measurable_pi_apply _,(head_of_slice (hl 0)).trans
    (single α ([] : Addr)).map_eq⟩,mcombine ha.measurable,?_⟩
  let Z : Stream A := {μ:=ρ₀}
  change (G Z).μ = ρ₀
  apply unique
  intro d
  apply slice_mono (Nat.le_succ d)
  rw [hl,he]
  exact growing η ha.measurable (s:=Z) (t:=P d) (hl d)

end
end Bethe.GW.Orchard
