module
public import Bethe.SeedHistory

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


variable (hc : R.Causal) {E : Set (I → A)} (hE : R.Visible i b E)
include hc hE

theorem resample_identity (j : I) (hj : j ∉ s) :
    (∫ z in E, R.partialLaw ν hf i b (insert j s) z x ∂copies I ν) =
      ∫ z in E, R.partialLaw ν hf i b s z x ∂copies I ν := by
  let D := E ∩ {z | ¬ R.mask i b z j}
  have hD : MeasurableSet D := hE.1.inter (R.mask_m i b j).compl
  have fresh (z : I → A) (a : A) (h : z ∈ D) : Function.update z j a ∈ D := by
    have hh := R.same_update i b hc z j a h.2
    exact ⟨(hE.2 _ _ hh).mp h.1,fun e => h.2 ((hh.1 j).mp e)⟩
  let F (u : Finset I) (z : I → A) := R.partialLaw ν hf i b u z x
  have h1 : (∫ z in D, F (insert j s) z ∂copies I ν) = ∫ z in D, F s z ∂copies I ν := by
    rw [← integral_indicator hD,← integral_indicator hD,
      ← average_refresh ν j ((R.partial_m ν hf i b x s).indicator hD)
        ((R.partial_int ν hf i b x s).indicator hD)]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ D
    · rw [Set.indicator_of_mem hz]
      refine (R.partial_step ν hf i b x s hc z j hj hz.2).trans ?_
      apply integral_congr_ae
      filter_upwards with a
      rw [Set.indicator_of_mem (fresh z a hz)]
    have hn (a : A) : Function.update z j a ∉ D := by
      intro hi
      have hh := fresh _ (z j) hi
      rw [Function.update_idem,Function.update_eq_self] at hh
      exact hz hh
    simp only [Set.indicator_of_notMem hz,Set.indicator_of_notMem (hn _),integral_zero]
  have h2 : (∫ z in E \ D, F (insert j s) z ∂copies I ν) =
      ∫ z in E \ D, F s z ∂copies I ν := by
    apply setIntegral_congr_fun (hE.1.diff hD)
    intro z hz
    exact R.unchanged ν hf i b x s z j (of_not_not fun h => hz.2 ⟨hz.1,h⟩)
  have hsub : D ⊆ E := Set.inter_subset_left
  have hs (u : Finset I) : IntegrableOn (F u) E (copies I ν) :=
    (R.partial_int ν hf i b x u).integrableOn
  rw [setIntegral_sdiff hD (hs _) hsub,setIntegral_sdiff hD (hs _) hsub,h1] at h2
  exact sub_left_inj.mp h2

theorem integrate_partial :
    (∫ z in E, R.partialLaw ν hf i b s z x ∂copies I ν) =
      ∫ z in E, hit (f z) x ∂copies I ν := by
  induction s using Finset.induction_on with
  | empty =>
    apply setIntegral_congr_fun hE.1
    intro z _
    change (∫ r, hit (f (R.splice i b ∅ z r)) x ∂copies I ν) = _
    have he (r : I → A) : R.splice i b ∅ z r = z := by funext l; simp [splice]
    simp [he]
  | insert j u hj ih => exact (R.resample_identity ν hf i b x u hc hE j hj).trans ih

/-- Test the conditional law on every event visible before, or after,
the chosen input. No countability or discreteness of the seed law. -/
theorem conditional_law (h : ∃ u, Reads u f) :
    (∫ z in E, R.posterior ν hf i b z x ∂copies I ν) =
      ∫ z in E, hit (f z) x ∂copies I ν := by
  obtain ⟨u,hu⟩ := h
  simp only [← R.partial_eq ν hf i b x u hu]
  exact R.integrate_partial ν hf i b x u hc hE

end Schedule
end
end Bethe.Reveal
