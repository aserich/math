module
public import Bethe.SeedRounds
public import Bethe.SeedChain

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

variable (i : I) (b : Bool) (x : X) (s : Finset I)


def splice (z r : I → A) (j : I) :=
  if j ∈ s ∧ ¬R.mask i b z j then r j else z j

theorem splice_m : Measurable (Function.uncurry (R.splice i b s)) := by
  apply Measurable.of_eval; intro j
  by_cases h : j ∈ s
  · simp only [Function.uncurry,splice,h,true_and]
    exact Measurable.ite ((R.mask_m i b j).compl.preimage measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd) ((measurable_pi_apply j).comp measurable_fst)
  simp only [Function.uncurry,splice,h,false_and,ite_false]
  exact (measurable_pi_apply j).comp measurable_fst

theorem splice_right (z : I → A) : Measurable (R.splice i b s z) :=
  (R.splice_m i b s).comp (measurable_const.prodMk measurable_id)

def partialLaw (z : I → A) (x : X) :=
  law (copies I ν) (hf.comp (R.splice_right i b s z)) x

theorem partial_m : Measurable (fun z => R.partialLaw ν hf i b s z x) :=
  ((hit_meas (hf.comp (R.splice_m i b s)) x).stronglyMeasurable.integral_prod_right'
      (ν:=copies I ν)).measurable

theorem partial_int : Integrable (fun z => R.partialLaw ν hf i b s z x) (copies I ν) := by
  apply int_bound (R.partial_m ν hf i b x s) (L:=1)
  intro z
  let d := law (copies I ν) (hf.comp (R.splice_right i b s z))
  exact (abs_of_nonneg (d.nn x)).trans_le (d.le x)

theorem partial_eq (h : Reads s f) (z : I → A) :
    R.partialLaw ν hf i b s z x = R.posterior ν hf i b z x := by
  change (∫ r, hit (f (R.splice i b s z r)) x ∂copies I ν) =
    ∫ r, hit (f (R.mix i b z r)) x ∂copies I ν
  apply integral_congr_ae
  filter_upwards with r
  have he : f (R.splice i b s z r) = f (R.mix i b z r) := by
    apply h
    intro j hj
    by_cases hm : R.mask i b z j <;> simp [splice,mix,hj,hm]
  rw [he]

theorem unchanged (z : I → A) (j : I) (h : R.mask i b z j) :
    R.partialLaw ν hf i b (insert j s) z x = R.partialLaw ν hf i b s z x := by
  have he : R.splice i b (insert j s) z = R.splice i b s z := by
    funext r l
    by_cases e : l = j <;> simp [splice,e,h]
  change (∫ r, hit (f (R.splice i b (insert j s) z r)) x ∂copies I ν) =
    ∫ r, hit (f (R.splice i b s z r)) x ∂copies I ν
  rw [he]

end Schedule
end
end Bethe.Reveal
