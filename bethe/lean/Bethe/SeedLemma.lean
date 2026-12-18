module
public import Bethe.SeedCMI
public import Bethe.SeedEntropy

@[expose] public section
namespace Bethe.Tree.SeedSystem
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open GW Reveal Reveal.Schedule
variable {T : Tree} {I A : Type} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]

variable (J : SeedSystem T I ν)


variable {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

def gain (B : Output T.V I A X) (v : T.V) (k : I) :=
  let m := (J.orders.plan v).history k false
  conditional_entropy ν (f:=B.f v) m -
    conditional_entropy ν (f:=B.f v) (m ⊔ MeasurableSpace.comap (fun z => z k) inferInstance)

variable (hc : ∀ v, (J.orders.plan v).Causal)
include hc

theorem gain_eq (B : Output T.V I A X) (v : T.V) (k : I) :
    J.gain B v k = B.info ν J.orders v k :=
  ((J.orders.plan v).mutual_information ν (B.measurable v) k (hc v) (B.finite v)).symm

/-- Lemma 3 directly in terms of Shannon conditional entropies
computed using Mathlib conditional expectations. -/
theorem seed_lemma [Countable I] (hf : T.FiniteMean) :
    (∫ v, ∑' k, (if k ∈ J.here v then J.gain J.spin v k else 0) ∂T.μ) +
    (∫ v, ∑ i ∈ T.ports v, ∑' k,
        (if k ∈ J.onEdge v i then J.gain (J.edge i) v k else 0) ∂T.μ) / 2 ≤
    (∫ v, ∑ i ∈ T.ports v, (J.edge i).entropy ν v ∂T.μ) / 2 -
    (∫ v, ((T.degree v : ℝ)-1) * J.spin.entropy ν v ∂T.μ) := by
  simp only [J.gain_eq hc]
  exact J.seed_bound hf

end
end Bethe.Tree.SeedSystem
