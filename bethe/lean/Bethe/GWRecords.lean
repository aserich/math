module
public import Bethe.GWFrontier

@[expose] public section
namespace Bethe.GW.Decor
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Orchard
variable {W c : ℝ} {D : Data W} {ξ : Law}

def correct (c : ℝ) (x : Raw W) (l : Addr) :=
  x l = emit c (x l).1 (fun i => x (l ++ [i]))

def good (W c : ℝ) : Set (Raw W) := {x | ∀ l, correct c x l}

theorem correct_m (c : ℝ) (l : Addr) : MeasurableSet {x : Raw W | correct c x l} :=
  measurableSet_eq_fun (measurable_pi_apply l) ((memit c).comp ((measurable_pi_apply l).fst.prodMk
    (Measurable.of_eval fun i => measurable_pi_apply (l ++ [i]))))

theorem good_m (W c : ℝ) : MeasurableSet (good W c) := by
  rw [good,Set.ofPred_forall]
  exact MeasurableSet.iInter (correct_m c)

def canopy (x : good W c) (i : ℕ) : good W c :=
  ⟨child x.val i, fun l => x.property (i::l)⟩

theorem mcanopy (i : ℕ) : Measurable (fun x : good W c => canopy x i) :=
  by
    have hm : Measurable (fun x : good W c => child x.val i) :=
      Measurable.of_eval (fun l => (measurable_pi_apply (i::l)).comp measurable_subtype_coe)
    exact hm.subtype_mk

def graft (c : ℝ) (z : Local W × (ℕ → good W c)) : good W c :=
  ⟨combine (emit c) (z.1,fun i => (z.2 i).val),by
    intro l
    cases l with
    | nil => rfl
    | cons i l => exact (z.2 i).property l⟩

theorem mgraft (c : ℝ) : Measurable (graft (W:=W) c) :=
  ((mcombine (memit c)).comp (measurable_fst.prodMk (Measurable.of_eval (fun i =>
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd))))).subtype_mk

def unpack (W c : ℝ) : (good W c) ≃ᵐ Local W × (ℕ → good W c) where
  toFun x := ((x.val []).1,canopy x)
  invFun z := graft c z
  left_inv x := by
    refine Subtype.ext (funext fun l => ?_)
    cases l with
    | nil => exact (x.property []).symm
    | cons _ _ => rfl
  right_inv _ := rfl
  measurable_toFun := ((measurable_pi_apply []).comp measurable_subtype_coe).fst.prodMk
    (Measurable.of_eval mcanopy)
  measurable_invFun := mgraft c

structure Scheme (D : Data W) [D.Positive] (c : ℝ) (ξ : Law) where
  μ : Measure (Raw W)
  [prob : IsProbabilityMeasure μ]
  tip : MeasurePreserving (fun x => x []) μ (frontier D c ξ)
  step : MeasurePreserving (combine (emit c)) ((D.bonds.prod D.palm).prod (copies ℕ μ)) μ

attribute [instance] Scheme.prob

namespace Scheme
variable [D.Positive] (S : Scheme D c ξ)

theorem stable (i : ℕ) : MeasurePreserving (fun x : Raw W => child x i) S.μ S.μ := by
  have hm : Measurable (fun x : Raw W => child x i) := Measurable.of_eval fun l =>
    measurable_pi_apply (i::l)
  refine ⟨hm,?_⟩
  conv_lhs => arg 2; rw [← S.step.map_eq]
  rw [Measure.map_map hm S.step.measurable]
  exact ((single S.μ i).comp (measurePreserving_snd (μ:=D.bonds.prod D.palm)
    (ν:=copies ℕ S.μ))).map_eq

theorem consistent_at (l : Addr) : ∀ᵐ x ∂S.μ, correct c x l := by
  induction l with
  | nil =>
    rw [← S.step.map_eq,ae_map_iff S.step.measurable.aemeasurable (correct_m c [])]
    exact Eventually.of_forall fun _ => rfl
  | cons i l ih => exact (S.stable i).quasiMeasurePreserving.ae ih

theorem consistent : ∀ᵐ x ∂S.μ, x ∈ good W c := ae_all_iff.mpr S.consistent_at

def law : Measure (good W c) := S.μ.comap Subtype.val

theorem include_map : MeasurePreserving Subtype.val S.law S.μ := by
  refine ⟨measurable_subtype_coe,?_⟩
  rw [law,map_comap_subtype_coe (good_m W c),Measure.restrict_eq_self_of_ae_mem S.consistent]

instance : IsProbabilityMeasure S.law := by
  refine ⟨?_⟩
  have he := S.include_map.measure_preimage (s:=Set.univ) MeasurableSet.univ.nullMeasurableSet
  rwa [Set.preimage_univ,measure_univ (μ:=S.μ)] at he

end Scheme

end
end Bethe.GW.Decor
