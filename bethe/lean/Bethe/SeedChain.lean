module
public import Bethe.SeedData
public import Bethe.Scan

@[expose] public section
namespace Bethe.Reveal
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {X Y : Type} [Fintype X] [Fintype Y]

namespace Schedule

open GW
variable {I A : Type} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (ν : Measure A) [IsProbabilityMeasure ν]
    (R : Schedule I A) {f : (I → A) → X} (hf : Measurable f)


def Reads (s : Finset I) (f : (I → A) → X) : Prop :=
  ∀ z r, (∀ i ∈ s, z i = r i) → f z = f r

theorem unused {s : Finset I} (h : Reads s f) {i : I} (hi : i ∉ s) :
    R.information ν hf i = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with z
  apply sub_eq_zero.mpr
  congr 1
  apply law_eq
  intro r; apply h
  intro j hj
  have hn : j ≠ i := fun e => hi (e ▸ hj)
  simp [mix,mask,hn]

def freeze (s : Finset I) (z r : I → A) (j : I) := if j ∈ s then z j else r j

theorem freeze_m (s : Finset I) (z : I → A) : Measurable (freeze s z) := by
  apply Measurable.of_eval; intro j
  by_cases hj : j ∈ s <;> simp only [freeze,hj,ite_true,ite_false]
  · exact measurable_const
  exact measurable_pi_apply _

def frozen (z : I → A) (s : Finset I) := (law (copies I ν) (hf.comp (freeze_m s z))).H

theorem frozen_eq {s : Finset I} (h : Reads s f) (z : I → A) (i : I) (b : Bool)
    (u : Finset I) (he : ∀ j ∈ s, j ∈ u ↔ R.mask i b z j) :
    frozen ν hf z u = (R.posterior ν hf i b z).H := by
  unfold frozen
  congr 1; apply law_eq
  intro r; apply h
  intro j hj
  simp only [freeze,mix,he j hj]

theorem frozen_full {s : Finset I} (h : Reads s f) (z : I → A) :
    frozen ν hf z s = 0 := by
  refine law_const (copies I ν) (a:=f z) (hf.comp (freeze_m s z)) ?_
  intro r; apply h
  intro j hj; simp [freeze,hj]

theorem frozen_empty (z : I → A) : frozen ν hf z ∅ = (law (copies I ν) hf).H := by
  rfl

theorem trajectory {s : Finset I} (h : Reads s f) (z : I → A) :
    (∑ i ∈ s, R.delta ν hf i z) = (law (copies I ν) hf).H := by
  let _ : IsStrictTotalOrder I (R.prior z) := {
    irrefl := R.ir z
    trans := R.trans z
    trichotomous := fun i j h₁ h₂ => by
      by_contra hn
      exact (R.total z i j hn).elim h₁ h₂ }
  let _ := linearOrderOfSTO (R.prior z)
  have he := telescope id Function.injective_id s (fun u => -frozen ν hf z u)
  rw [frozen_full ν hf h,frozen_empty,neg_zero,zero_sub,neg_neg] at he
  refine Eq.trans (sum_congr rfl ?_) he
  intro i hi
  rw [R.frozen_eq ν hf h z i true (insert i (before id s i)) (by
        intro j hj
        rw [mem_insert,mem_before]
        change (j = i ∨ j ∈ s ∧ R.prior z j i) ↔ _
        simp [hj,mask,or_comm]),
      R.frozen_eq ν hf h z i false (before id s i) (by
        intro j hj
        rw [mem_before]
        change (j ∈ s ∧ R.prior z j i) ↔ _
        simp [hj,mask]),delta]
  ring

theorem chain {s : Finset I} (h : Reads s f) :
    (∑ i ∈ s, R.information ν hf i) = (law (copies I ν) hf).H := by
  unfold information
  rw [← integral_finsetSum s (fun i _ => R.delta_int ν hf i)]
  simp [R.trajectory ν hf h]

theorem chain_all (h : ∃ s, Reads s f) :
    (∑' i, R.information ν hf i) = (law (copies I ν) hf).H := by
  obtain ⟨s,hs⟩ := h
  exact (tsum_eq_sum (s:=s) (fun i hi => R.unused ν hf hs hi)).trans (R.chain ν hf hs)

end Schedule
end
end Bethe.Reveal
