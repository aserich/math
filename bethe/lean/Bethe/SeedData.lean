module
public import Bethe.SeedPosterior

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


theorem projected (g : X → Y) (hg : Measurable (g ∘ f)) (i : I) (b : Bool) (z : I → A) :
    R.posterior ν hg i b z = (R.posterior ν hf i b z).image g :=
  law_map (copies I ν) (hf.comp (R.mix_right i b z)) g _

theorem data (g : X → Y) (hg : Measurable (g ∘ f)) (i : I) :
    R.information ν hg i ≤ R.information ν hf i := by
  have cmp (z : I → A) :
      (∫ a, R.delta ν hg i (Function.update z i a) ∂ν) ≤
        (∫ a, R.delta ν hf i (Function.update z i a) ∂ν) := by
    simp only [avg_delta,R.projected ν hf g hg]
    exact (R.barycenter ν hf i z).data (R.post_seed ν hf i z) g
  have int {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
      {u : (I → A) → B} (hu : Measurable u) :
      Integrable (fun z => ∫ a, R.delta ν hu i (Function.update z i a) ∂ν) (copies I ν) :=
    ((refresh_law ν i).integrable_comp_of_integrable (R.delta_int ν hu i)).integral_prod_left
  unfold information
  rw [← average_refresh ν i (R.delta_m ν hf i) (R.delta_int ν hf i),
    ← average_refresh ν i (R.delta_m ν hg i) (R.delta_int ν hg i)]
  exact integral_mono (int hg) (int hf) cmp

theorem info_eq {f' : (I → A) → X} (hf' : Measurable f') (e : ∀ z, f z = f' z) (i : I) :
    R.information ν hf i = R.information ν hf' i := by
  have h := funext e; subst f'; rfl

theorem info_image (g : X → Y) (hg : Measurable (g ∘ f)) (h : Function.Injective g) (i : I) :
    R.information ν hg i = R.information ν hf i := by
  simp only [information,delta,R.projected ν hf g hg,Dist.image_entropy _ h]

theorem info_le (i : I) : R.information ν hf i ≤ Fintype.card X := by
  refine (integral_mono (R.delta_int ν hf i) (integrable_const (Fintype.card X:ℝ))
    (fun z => (sub_le_self _ (Dist.H_nonneg _)).trans (Dist.H_le _))).trans_eq ?_
  simp

end Schedule
end
end Bethe.Reveal
