module
public import Bethe.GWExtend

@[expose] public section
namespace Bethe.GW.Orchard
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

structure Stream (A : Type) [MeasurableSpace A] where
  μ : Measure (Orchard A)
  [prob : IsProbabilityMeasure μ]

attribute [instance] Stream.prob

variable {A E : Type} [MeasurableSpace A] [MeasurableSpace E]
    {μ ν : Measure (Orchard A)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (η : Measure E) [IsProbabilityMeasure η] (a : E → (ℕ → A) → A)

def combine (z : E × (ℕ → Orchard A)) : Orchard A :=
  fill (a z.1 (fun i => z.2 i [])) z.2

omit [MeasurableSpace E] [MeasurableSpace A] in
theorem comb_head (z : E × (ℕ → Orchard A)) :
    combine a z [] = a z.1 (fun i => z.2 i []) := rfl

variable {a}
theorem mcombine (ha : Measurable (Function.uncurry a)) : Measurable (combine a) :=
  (openWord A).symm.measurable.comp ((ha.comp (measurable_fst.prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply []).comp
      ((measurable_pi_apply i).comp measurable_snd)))).prodMk measurable_snd)

def grow (ha : Measurable (Function.uncurry a)) (s : Stream A) : Stream A where
  μ := (η.prod (copies ℕ s.μ)).map (combine a)
  prob := map_prob _ (mcombine ha)

theorem prep (d : ℕ) :
    MeasurePreserving (fun z : E × (ℕ → Orchard A) => (z.1,slice d ∘ z.2))
      (η.prod (copies ℕ μ))
      (η.prod (@copies _ _ ℕ (μ.map (slice d)) (map_prob μ (mslice d)))) := by
  let _ := map_prob μ (mslice d)
  exact (MeasurePreserving.id η).prod (run (show MeasurePreserving (slice d) μ
    (μ.map (slice d)) from ⟨mslice d,rfl⟩) ℕ)

omit [MeasurableSpace A] [MeasurableSpace E] in
theorem combine_slice (a : E → (ℕ → A) → A) (d : ℕ) (z : E × (ℕ → Orchard A)) :
    slice (d+1) (combine a (z.1,slice d ∘ z.2)) = slice (d+1) (combine a z) := by
  have he : (fun i => (slice d ∘ z.2) i []) = (fun i => z.2 i []) :=
    funext fun _ => slice_head ..
  funext l
  unfold slice
  rw [Function.comp_apply,Function.comp_apply]
  by_cases hl : l.length ≤ d+1
  · rw [pin,ite_eq_left hl]
    cases l with
    | nil => rw [comb_head,comb_head];exact congrArg (a z.1) he
    | cons i l => exact cuts (z.2 i) d (Nat.le_of_succ_le_succ hl)
  rw [pin,ite_eq_right hl,comb_head,comb_head]
  exact congrArg (a z.1) he

theorem grow_slice (ha : Measurable (Function.uncurry a)) (s : Stream A) (d : ℕ) :
    (grow η ha s).μ.map (slice (d+1)) =
      (grow η ha (@Stream.mk A _ (s.μ.map (slice d)) (map_prob _ (mslice d)))).μ.map (slice (d+1)) := by
  have hp := prep (μ:=s.μ) η d
  dsimp only [grow]
  rw [← hp.map_eq,Measure.map_map (mcombine ha) hp.measurable,
    Measure.map_map (mslice _) (mcombine ha),Measure.map_map (mslice _) ((mcombine ha).comp hp.measurable)]
  exact congrArg (fun f => Measure.map f _) (funext fun z => (combine_slice a d z).symm)

theorem growing (ha : Measurable (Function.uncurry a)) {s t : Stream A} {d : ℕ}
    (h : s.μ.map (slice d) = t.μ.map (slice d)) :
    (grow η ha s).μ.map (slice (d+1)) = (grow η ha t).μ.map (slice (d+1)) := by
  rw [grow_slice η ha s,grow_slice η ha t]
  have he : ((@Stream.mk A _ (s.μ.map (slice d)) (map_prob _ (mslice d))) : Stream A) =
      (@Stream.mk A _ (t.μ.map (slice d)) (map_prob _ (mslice d))) := by simp only [h]
  rw [he]

end
end Bethe.GW.Orchard
