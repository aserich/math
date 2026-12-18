module
public import Bethe.SeedSchedule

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


def posterior (i : I) (after : Bool) (z : I → A) :=
  law (copies I ν) (hf.comp (R.mix_right i after z))

theorem post_m (i : I) (after : Bool) :
    Kernel (R.posterior ν hf i after) := by
  exact law_kernel (copies I ν) (g:=fun z => f ∘ R.mix i after z) (hf.comp (R.mix_m i after))
    (fun z => hf.comp (R.mix_right i after z))

theorem before_eq (i : I) (z : I → A) (a : A) :
    R.posterior ν hf i false (Function.update z i a) = R.posterior ν hf i false z := by
  apply law_eq
  intro r; simp only [Function.comp_apply,refresh_before]

theorem post_seed (i : I) (z : I → A) :
    Kernel (fun a => R.posterior ν hf i true (Function.update z i a)) :=
  fun y => (R.post_m ν hf i true y).comp (measurable_update z)

theorem barycenter (i : I) (z : I → A) :
    Average ν (fun a => R.posterior ν hf i true (Function.update z i a))
      (R.posterior ν hf i false z) := by
  intro y
  let g (r : I → A) := hit (f (R.mix i false z r)) y
  have hm : Measurable g := hit_meas (hf.comp (R.mix_right i false z)) y
  let d (u : (I → A) × A) := g (refresh i u)
  have he := refresh_law ν i
  have hi : Integrable g (copies I ν) := hit_int _ (hf.comp (R.mix_right i false z)) y
  have hd : Integrable d ((copies I ν).prod ν) := he.integrable_comp_of_integrable hi
  refine Eq.trans ?_ ((integral_prod_symm d hd).symm.trans (GW.expectation he hm))
  apply integral_congr_ae
  filter_upwards with a
  change (∫ r, hit (f (R.mix i true (Function.update z i a) r)) y ∂copies I ν) = _
  simp only [refresh_after,d,g,refresh]

def delta (i : I) (z : I → A) :=
  (R.posterior ν hf i false z).H - (R.posterior ν hf i true z).H

theorem delta_m (i : I) : Measurable (R.delta ν hf i) :=
  (Dist.meas_entropy (R.post_m ν hf i false)).sub (Dist.meas_entropy (R.post_m ν hf i true))

theorem delta_int (i : I) : Integrable (R.delta ν hf i) (copies I ν) :=
  (Dist.int_entropy _ (R.post_m ν hf i false)).sub (Dist.int_entropy _ (R.post_m ν hf i true))

/-- The expected entropy drop at a given seed. -/
def information (i : I) := ∫ z, R.delta ν hf i z ∂copies I ν

theorem avg_delta (i : I) (z : I → A) :
    (∫ a, R.delta ν hf i (Function.update z i a) ∂ν) =
      (R.posterior ν hf i false z).H -
        (∫ a, (R.posterior ν hf i true (Function.update z i a)).H ∂ν) := by
  simp only [delta,before_eq]
  rw [integral_sub (integrable_const _) (Dist.int_entropy ν (R.post_seed ν hf i z))]
  simp

theorem nn (i : I) : 0 ≤ R.information ν hf i := by
  unfold information
  rw [← average_refresh ν i (R.delta_m ν hf i) (R.delta_int ν hf i)]
  refine integral_nonneg fun z => ?_
  rw [avg_delta]
  exact sub_nonneg.mpr ((R.barycenter ν hf i z).entropy (R.post_seed ν hf i z))

end Schedule
end
end Bethe.Reveal
