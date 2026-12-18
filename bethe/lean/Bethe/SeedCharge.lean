module
public import Bethe.SeedExperiment
public import Bethe.Transport

@[expose] public section
namespace Bethe.Reveal
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {X Y : Type} [Fintype X] [Fintype Y]

open GW
variable {I A V : Type} [MeasurableSpace V] [MeasurableSpace A]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (ν : Measure A) [IsProbabilityMeasure ν]


namespace Output
variable (F : Field V I A) (B : Output V I A X)

def part (v : V) (s : Set I) (i : I) := if i ∈ s then B.info ν F v i else 0
def charge (v : V) (s : Set I) := ∑' i, B.part ν F v s i

theorem finite_part (v : V) (s : Set I) : Summable (B.part ν F v s) := by
  obtain ⟨u,h⟩ := B.supported ν F v
  exact summable_of_ne_finset_zero (s:=u) (fun i hi => by simp [part,h i hi])

theorem summable (v : V) : Summable (B.info ν F v) := by
  obtain ⟨u,h⟩ := B.supported ν F v
  exact summable_of_ne_finset_zero h

theorem charge_nn (v : V) (s : Set I) : 0 ≤ B.charge ν F v s :=
  tsum_nonneg fun i => by unfold part;split;exact B.info_nn ν F v i;exact le_rfl

theorem charge_le (v : V) (s : Set I) : B.charge ν F v s ≤ B.entropy ν v := by
  rw [← B.chain ν F v]
  exact (B.finite_part ν F v s).tsum_le_tsum (fun i => by
    unfold part; split;exact le_rfl;exact B.info_nn ν F v i) (B.summable ν F v)

theorem charge_m [Countable I] {s : V → Set I}
    (hm : ∀ i, MeasurableSet {v | i ∈ s v}) :
    Measurable fun v => B.charge ν F v (s v) :=
  Measurable.tsum (fun i => Measurable.ite (hm i) (B.info_m ν F i) measurable_const)

theorem charge_abs (v : V) (s : Set I) : |B.charge ν F v s| ≤ Fintype.card X := by
  rw [abs_of_nonneg (B.charge_nn _ _ _ _)]
  exact (B.charge_le _ _ _ _).trans (B.entropy_le ν v)

theorem charge_sum (v : V) (s : Set I) {u : Finset I} (hu : ∀ i ∉ u, B.info ν F v i = 0) :
    B.charge ν F v s = ∑ i ∈ u, B.part ν F v s i :=
  tsum_eq_sum (fun i hi => by simp [part, hu i hi])

end Output
end
end Bethe.Reveal
