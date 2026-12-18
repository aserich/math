module
public import Bethe.SeedLaw

@[expose] public section
namespace Bethe.Reveal
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {I A : Type} [MeasurableSpace A]


/-- The order at a fixed rooted tree. Priorities can be random. The only
predictability needed here is that resampling the seed about to be drawn
cannot change which seeds preceded it. -/
structure Schedule (I A : Type) [MeasurableSpace A] where
  prior : (I → A) → I → I → Prop
  meas : ∀ i j, MeasurableSet {z | prior z i j}
  ir : ∀ z i, ¬prior z i i
  total : ∀ z i j, i ≠ j → prior z i j ∨ prior z j i
  trans : ∀ z i j k, prior z i j → prior z j k → prior z i k
  fixed : ∀ z i a j, prior (Function.update z i a) j i ↔ prior z j i

namespace Schedule

variable (R : Schedule I A)

def mask (i : I) (after : Bool) (z : I → A) (j : I) := R.prior z j i ∨ (after = true ∧ j = i)

theorem mask_m (i : I) (after : Bool) (j : I) :
    MeasurableSet {z | R.mask i after z j} := by
  by_cases h : after = true ∧ j = i
  · simp [mask,h]
  simpa only [mask, h, or_false] using R.meas j i

/-- Hold the revealed coordinates at their observed values and resample
the others. This computes conditional laws without conditioning on a
point of positive probability. -/
def mix (i : I) (after : Bool) (z r : I → A) (j : I) :=
  if R.mask i after z j then z j else r j

theorem mix_m (i : I) (after : Bool) : Measurable (Function.uncurry (R.mix i after)) := by
  exact Measurable.of_eval (fun j => Measurable.ite
    ((R.mask_m i after j).preimage measurable_fst) ((measurable_pi_apply j).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd))

theorem mix_right (i : I) (after : Bool) (z : I → A) : Measurable (R.mix i after z) :=
  (R.mix_m i after).comp (measurable_const.prodMk measurable_id)

theorem refresh_before (i : I) (z : I → A) (a : A) (r : I → A) :
    R.mix i false (Function.update z i a) r = R.mix i false z r := by
  funext j
  by_cases h : j = i <;> simp [h,mix,mask,R.fixed,R.ir]

theorem refresh_after (i : I) (z : I → A) (a : A) (r : I → A) :
    R.mix i true (Function.update z i a) r = R.mix i false z (Function.update r i a) := by
  funext j
  by_cases h : j = i <;> simp [h,mix,mask,R.fixed,R.ir]

theorem no_reverse {z : I → A} {i j : I} (h : R.prior z i j) : ¬R.prior z j i :=
  fun k => R.ir z i (R.trans z _ _ _ h k)

end Schedule

end
end Bethe.Reveal
