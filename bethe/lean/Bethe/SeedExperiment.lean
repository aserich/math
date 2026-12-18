module
public import Bethe.SeedChain
public import Bethe.SeedRename

@[expose] public section
namespace Bethe.Reveal
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {X Y : Type} [Fintype X] [Fintype Y]

open GW
variable {I A V : Type} [MeasurableSpace V] [MeasurableSpace A]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (ν : Measure A) [IsProbabilityMeasure ν]


/-- The state V records the marked tree. Its law is kept separate
from the product distribution of the independent inputs. -/
structure Field (V I A : Type) [MeasurableSpace V] [MeasurableSpace A] where
  plan : V → Schedule I A
  mp : ∀ i j, MeasurableSet {w : V × (I → A) | (plan w.1).prior w.2 i j}

structure Output (V I A X : Type) [MeasurableSpace V] [MeasurableSpace A] [MeasurableSpace X] where
  f : V → (I → A) → X
  joint : Measurable (Function.uncurry f)
  finite : ∀ v, ∃ s, Schedule.Reads s (f v)

namespace Output
variable (F : Field V I A) (B : Output V I A X)

omit [Fintype X] [MeasurableSingletonClass X] in
theorem measurable (v : V) : Measurable (B.f v) :=
  B.joint.comp (measurable_const.prodMk measurable_id)

def entropy (v : V) := (law (copies I ν) (B.measurable v)).H

theorem entropy_m : Measurable (B.entropy ν) :=
  Dist.meas_entropy (law_kernel _ B.joint B.measurable)

theorem entropy_nn (v : V) : 0 ≤ B.entropy ν v := Dist.H_nonneg _
theorem entropy_le (v : V) : B.entropy ν v ≤ Fintype.card X := Dist.H_le _

def post (i : I) (b : Bool) (w : V × (I → A)) :=
  (F.plan w.1).posterior ν (B.measurable w.1) i b w.2

theorem pred_m (i : I) (b : Bool) (j : I) :
    MeasurableSet {w : V × (I → A) | (F.plan w.1).mask i b w.2 j} := by
  by_cases h : b = true ∧ j = i
  · simp [Schedule.mask,h]
  simpa only [Schedule.mask,h,or_false] using F.mp j i

theorem post_m (i : I) (b : Bool) : Kernel (B.post ν F i b) := by
  let mix (p : (V × (I → A)) × (I → A)) := (F.plan p.1.1).mix i b p.1.2 p.2
  have hm : Measurable mix :=
    Measurable.of_eval (fun j => Measurable.ite ((pred_m F i b j).preimage measurable_fst)
      ((measurable_pi_apply j).comp measurable_fst.snd) ((measurable_pi_apply j).comp measurable_snd))
  exact law_kernel (copies I ν)
    (g:=fun w : V × (I → A) => B.f w.1 ∘ (F.plan w.1).mix i b w.2)
    (B.joint.comp (measurable_fst.fst.prodMk hm))
    (fun w => (B.measurable w.1).comp ((F.plan w.1).mix_right _ _ _))

def info (v : V) (i : I) := (F.plan v).information ν (B.measurable v) i

theorem info_m (i : I) : Measurable fun v => B.info ν F v i :=
  (((Dist.meas_entropy (B.post_m ν F i false)).sub
    (Dist.meas_entropy (B.post_m ν F i true))).stronglyMeasurable.integral_prod_right'
      (ν:=copies I ν)).measurable

theorem info_nn (v : V) (i : I) : 0 ≤ B.info ν F v i :=
  (F.plan v).nn _ (B.measurable v) i

theorem chain (v : V) : (∑' i, B.info ν F v i) = B.entropy ν v :=
  (F.plan v).chain_all _ (B.measurable v) (B.finite v)

theorem supported (v : V) : ∃ s : Finset I, ∀ i ∉ s, B.info ν F v i = 0 := by
  obtain ⟨s,h⟩ := B.finite v
  exact ⟨s,fun i hi => (F.plan v).unused ν (B.measurable v) h hi⟩

end Output
end
end Bethe.Reveal
