module
public import Bethe.SeedSplice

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


def Same (z r : I → A) := (∀ j, R.mask i b r j ↔ R.mask i b z j) ∧
  ∀ j, R.mask i b z j → z j = r j

/-- An observable event at this cut of the reveal order. -/
def Visible (E : Set (I → A)) := MeasurableSet E ∧
  ∀ z r, R.Same i b z r → (z ∈ E ↔ r ∈ E)

theorem same_post {z r : I → A} (h : R.Same i b z r) :
    R.posterior ν hf i b z = R.posterior ν hf i b r := by
  apply law_eq
  intro u
  have he : R.mix i b z u = R.mix i b r u := by
    funext j
    by_cases hj : R.mask i b z j
    · simp [mix,h.1 j,hj,h.2 j hj]
    simp [mix,h.1 j,hj]
  simp [he]

variable (hc : R.Causal)
include hc

theorem same_update (z : I → A) (j : I) (a : A) (hj : ¬R.mask i b z j) :
    R.Same i b z (Function.update z j a) := by
  refine ⟨hc z i b j a hj,?_⟩
  intro k hk
  exact (Function.update_of_ne (show k ≠ j from fun e => hj (e ▸ hk)) _ _).symm

theorem splice_one (z : I → A) (j : I) (hj : j ∉ s) (hm : ¬R.mask i b z j)
    (a : A) (u : I → A) :
    R.splice i b (insert j s) z (Function.update u j a) =
      R.splice i b s (Function.update z j a) u := by
  funext k
  by_cases e : k = j
  · simp [splice,e,hm,hj]
  simp [splice,e,hc z i b j a hm k]

theorem partial_step (z : I → A) (j : I) (hj : j ∉ s) (hm : ¬R.mask i b z j) :
    R.partialLaw ν hf i b (insert j s) z x =
      ∫ a, R.partialLaw ν hf i b s (Function.update z j a) x ∂ν := by
  let g (u : I → A) := hit (f (R.splice i b (insert j s) z u)) x
  have hg : Measurable g := hit_meas (hf.comp (R.splice_right i b (insert j s) z)) x
  have hi : Integrable g (copies I ν) := hit_int _ (hf.comp (R.splice_right i b (insert j s) z)) x
  let d (u : (I → A) × A) := g (refresh j u)
  have he := refresh_law ν j
  have hd : Integrable d ((copies I ν).prod ν) := he.integrable_comp_of_integrable hi
  refine (GW.expectation he hg).symm.trans ((integral_prod_symm d hd).trans ?_)
  apply integral_congr_ae
  filter_upwards with a
  change _ = ∫ u, hit (f (R.splice i b s (Function.update z j a) u)) x ∂copies I ν
  simp only [d,g,refresh,R.splice_one i b s hc z j hj hm]

end Schedule
end
end Bethe.Reveal
