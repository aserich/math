module
public import Bethe.Shares
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


/-! Label edges by the sequence of port pairs along their path from the
root. Only reduced words occur in the tree. We extend re-rooting to the
unused words as well, so that it acts on an ordinary product space. -/

abbrev Letter := ℕ × ℕ
abbrev Address := List Letter
abbrev Cloud (A : Type) := Address → A

namespace Address

def jump (a : Letter) : Address → Address
  | [] => []
  | b::t =>
    if b = a.swap then
      match t with
      | [] => [a]
      | d::s => if d = a then a::a.swap::s else d::s
    else a::b::t

theorem jump_forward {a b : Letter} (h : b ≠ a.swap) (t : Address) :
    jump a (b::t) = a::b::t := by simp [jump,h]

@[simp] theorem jump_back (a : Letter) : jump a [a.swap] = [a] := by simp [jump]

theorem jump_cancel (a : Letter) : Function.LeftInverse (jump a.swap) (jump a) := by
  intro t
  cases t with
  | nil => rfl
  | cons b t =>
    by_cases h : b = a.swap
    · subst b
      cases t with
      | nil => simp [jump]
      | cons d t =>
        by_cases e : d = a
        · subst d; simp [jump]
        simp [jump,e]
    simp [jump,h]

def shift {A : Type} (a : Letter) (z : Cloud A) := z ∘ jump a

@[simp] theorem shift_twice {A : Type} (a : Letter) (z : Cloud A) :
    shift a.swap (shift a z) = z := by
  funext t
  exact congrArg z (by simpa only [Prod.swap_swap] using jump_cancel a.swap t)

variable {A : Type} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]

def iid : Measure (Cloud A) := Measure.infinitePi (fun _ => ν)

instance iid_prob : IsProbabilityMeasure (iid ν) := by unfold iid; infer_instance

theorem preserve (f : Address → Address) (h : Function.Injective f) :
    MeasurePreserving (fun z : Cloud A => z ∘ f) (iid ν) (iid ν) :=
  ⟨Measurable.of_eval (fun i => measurable_pi_apply (f i)),Measure.map_infinitePi_infinitePi_of_inj h⟩

theorem shift_preserves (a : Letter) : MeasurePreserving (shift a) (iid ν) (iid ν) :=
  preserve ν _ (jump_cancel a).injective

theorem eval (t : Address) : MeasurePreserving (fun z : Cloud A => z t) (iid ν) ν :=
  ⟨measurable_pi_apply t, Measure.infinitePi_map_eval (fun _ => ν) t⟩

end Address

end
end Bethe
