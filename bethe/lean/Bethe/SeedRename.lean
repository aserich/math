module
public import Bethe.SeedData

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


def rename (e : Equiv.Perm I) (z : I → A) := z ∘ e.symm

theorem rename_law (e : Equiv.Perm I) :
    MeasurePreserving (rename e) (copies I ν) (copies I ν) :=
  ⟨Measurable.of_eval (fun i => measurable_pi_apply (e.symm i)),
    Measure.map_infinitePi_infinitePi_of_inj e.symm.injective⟩

def Agrees (S : Schedule I A) (e : Equiv.Perm I) (z : I → A) :=
  ∀ i j, S.prior (rename e z) (e i) (e j) ↔ R.prior z i j

variable {R : Schedule I A} {S : Schedule I A} {e : Equiv.Perm I}

theorem mix_eq {z : I → A} (hz : R.Agrees S e z) (r : I → A) (i : I) (b : Bool) :
    S.mix (e i) b (rename e z) (rename e r) = rename e (R.mix i b z r) := by
  funext j
  obtain ⟨l,rfl⟩ := e.surjective j
  unfold mix mask
  rw [hz]
  simp [rename,e.injective.eq_iff]

theorem same_info {g : (I → A) → X} (hg : Measurable g)
    (hs : ∀ᵐ z ∂copies I ν, R.Agrees S e z)
    (he : ∀ z, f z = g (rename e z)) (i : I) :
    R.information ν hf i = S.information ν hg (e i) := by
  unfold information
  refine Eq.trans ?_ (GW.expectation (rename_law ν e) (S.delta_m ν hg (e i)))
  apply integral_congr_ae
  filter_upwards [hs] with z hz
  have hh (b : Bool) : R.posterior ν hf i b z =
      S.posterior ν hg (e i) b (rename e z) := by
    refine law_change _ (rename_law ν e) (hf.comp (R.mix_right _ _ _))
      (hg.comp (S.mix_right _ _ _)) ?_
    intro r
    simp only [Function.comp_apply,mix_eq hz,he]
  simp only [delta,hh]

theorem project_le {g : (I → A) → Y} (hg : Measurable g) (k : X → Y)
    (he : ∀ z, g z = k (f z)) (i : I) :
    R.information ν hg i ≤ R.information ν hf i := by
  have hm : Measurable (k ∘ f) := Measurable.of_discrete.comp hf
  rw [R.info_eq ν hg hm he]
  exact R.data ν hf k hm i

theorem change_le {g : (I → A) → Y} (hg : Measurable g) (k : X → Y)
    (hs : ∀ᵐ z ∂copies I ν, R.Agrees S e z)
    (he : ∀ z, g (rename e z) = k (f z)) (i : I) :
    S.information ν hg (e i) ≤ R.information ν hf i := by
  have hm : Measurable (k ∘ f) := Measurable.of_discrete.comp hf
  rw [← same_info ν hm hg hs (fun z => (he z).symm)]
  exact R.data ν hf k hm i

end Schedule
end
end Bethe.Reveal
