module
public import Bethe.Events

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

variable {X V : Type} [MeasurableSpace X] [MeasurableSpace V]
  {μ : Measure X} {ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def duo (d : Bool) (S : Set V) : Set (Bool → V) :=
  {z | z false ∈ S ∧ (d = true → z true ∈ S)}

def moment (d : Bool) (p : ℝ) := if d then p^2 else p

theorem duo_meas (d : Bool) {S : Set V} (hs : MeasurableSet S) : MeasurableSet (duo d S) := by
  cases d
  · simp only [duo,Bool.false_eq_true,false_implies,and_true]
    exact measurable_pi_apply false hs
  simp only [duo,forall_true_left]
  exact (measurable_pi_apply false hs).inter (measurable_pi_apply true hs)

theorem duo_prob (d : Bool) {S : Set V} (hs : MeasurableSet S) :
    (copies Bool ν).real (duo d S) = moment d (ν.real S) := by
  cases d
  · simp only [duo,Bool.false_eq_true,false_implies,and_true]
    exact (single ν false).measureReal_preimage hs.nullMeasurableSet
  have he : MeasurePreserving (fun z : Bool → V => (z false,z true)) (copies Bool ν) (ν.prod ν) :=
    ⟨(measurable_pi_apply false).prodMk (measurable_pi_apply true),
      Measure.infinitePi_map_eval_prod (P:=fun _ => ν) (by decide : false ≠ true)⟩
  have hu : duo true S = (fun z : Bool → V => (z false,z true)) ⁻¹' (S ×ˢ S) := by
    ext; simp [duo]
  rw [hu,he.measureReal_preimage (hs.prod hs).nullMeasurableSet,measureReal_prod_prod,moment]
  simp [sq]

theorem real_fubini {S : Set (X × V)} (hs : MeasurableSet S) :
    (μ.prod ν).real S = ∫ x, ν.real (Prod.mk x ⁻¹' S) ∂μ := by
  rw [← integral_indicator_one hs]
  refine (integral_prod (S.indicator (1 : X × V → ℝ)) ((integrable_const _).indicator hs)).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun x => by
    dsimp only
    rw [← integral_indicator_one (μ:=ν) (s:=Prod.mk x ⁻¹' S) ((measurable_const.prodMk measurable_id) hs)]
    rfl)

def two (d : Bool) (A : X → Set V) : Set (X × (Bool → V)) :=
  {z | z.2 ∈ duo d (A z.1)}

theorem two_meas [Countable V] [MeasurableSingletonClass V] (d : Bool) {A : X → Set V}
    (h : ∀ v, MeasurableSet {x | v ∈ A x}) : MeasurableSet (two d A) := by
  suffices he : Measurable (fun z : X × (Bool → V) => z ∈ two d A) by
    exact measurableSet_setOfPred.mpr he
  refine measurable_from_prod_countable_left fun z => ?_
  apply measurableSet_setOfPred.mp
  cases d
  · simpa only [two,duo,Set.mem_ofPred_eq,Bool.false_eq_true,false_implies,and_true]
      using h (z false)
  simp only [two,duo,Set.mem_ofPred_eq,forall_true_left]
  exact (h (z false)).inter (h (z true))

theorem two_prob [Countable V] [MeasurableSingletonClass V] (d : Bool) {A : X → Set V}
    (h : ∀ v, MeasurableSet {x | v ∈ A x}) :
    (μ.prod (copies Bool ν)).real (two d A) = ∫ x, moment d (ν.real (A x)) ∂μ := by
  rw [real_fubini (two_meas d h)]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    duo_prob d ((Set.to_countable (A x)).measurableSet))

end
end Bethe.CM
