module

public import OddSpin.Hierarchy

@[expose] public section

namespace OddSpin.Boolean
open Kernel
noncomputable section


/-!
Change a probability kernel at every level of a finite hierarchy.
The additional independent tree need not carry the same kind of mark.
-/

@[reducible] def Tree (X : Type) : List ℝ → Type
  | [] => X
  | _::ms => Law (Tree X ms)

variable {X Y Z : Type}

def value : (ms : List ℝ) → (X → ℝ) → Tree X ms → ℝ
  | [], F, x => F x
  | m::ms, F, μ =>
    Real.log (Law.avg (X := Tree X ms) μ (fun x => level m (value ms F x))) / m

def product : (ms : List ℝ) → Tree X ms → Tree Y ms → Tree (X × Y) ms
  | [], x, y => (x,y)
  | _::ms, μ, ν =>
    Law.bind₂ (X := Tree X ms) (Y := Tree Y ms) μ ν (product ms)

def push : (ms : List ℝ) → (X → Y) → Tree X ms → Tree Y ms
  | [], f, x => f x
  | _::ms, f, μ => Law.map (X := Tree X ms) (push ms f) μ

def nodeTilt (m : ℝ) (ms : List ℝ) (F : X → ℝ) (μ : Law (Tree X ms)) :=
  μ.tilt (fun x => level m (value ms F x)) (fun _ => Real.exp_pos _)

def changed : (ms : List ℝ) → (X → ℝ) → Tree X ms → Tree X ms
  | [], _, x => x
  | m::ms, F, μ => (nodeTilt m ms F μ).map (changed ms F)

theorem power_value {m : ℝ} (hm : 0 < m) (ms : List ℝ) (F : X → ℝ)
    (μ : Law (Tree X ms)) :
    Real.exp (m * value (m::ms) F μ) = μ.avg (fun x => level m (value ms F x)) := by
  change Real.exp (m*(Real.log (μ.avg (fun x => level m (value ms F x)))/m)) = _
  rw [mul_div_cancel₀ _ hm.ne',Real.exp_log
    (μ.positive_avg (f := fun x => level m (value ms F x)) (fun _ => Real.exp_pos _))]

theorem value_push (ms : List ℝ) (F : Y → ℝ) (f : X → Y) (μ : Tree X ms) :
    value ms F (push ms f μ) = value ms (fun x => F (f x)) μ := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change Law (Tree X ms) at μ
    simp only [push,value,Law.map_avg,ih]

theorem value_pair_push (ms : List ℝ) (G : Y × Z → ℝ) (f : X → Y)
    (μ : Tree X ms) (ν : Tree Z ms) :
    value ms G (product ms (push ms f μ) ν) =
    value ms (fun p => G (f p.1,p.2)) (product ms μ ν) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change Law (Tree X ms) at μ
    change Law (Tree Z ms) at ν
    simp only [push,product,value,Law.bind₂_avg,Law.map_avg,ih]

theorem value_change {ms : List ℝ} (ho : ordered ms) (F : X → ℝ) (G : X × Y → ℝ)
    (μ : Tree X ms) (ν : Tree Y ms) :
    value ms G (product ms μ ν) - value ms F μ =
      value ms (fun p => G p - F p.1) (product ms (changed ms F μ) ν) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨hm,_,ht⟩ := ho
    change Law (Tree X ms) at μ
    change Law (Tree Y ms) at ν
    apply mul_left_cancel₀ hm.ne'
    apply Real.exp_injective
    rw [mul_sub, Real.exp_sub]
    change Real.exp (m * value (m::ms) G (μ.bind₂ ν (product ms))) /
      Real.exp (m * value (m::ms) F μ) =
      Real.exp (m*value (m::ms) _ (((nodeTilt m ms F μ).map (changed ms F)).bind₂ ν (product ms)))
    rw [power_value hm, power_value hm, power_value hm, Law.bind₂_avg, Law.bind₂_avg,
      Law.map_avg, nodeTilt, Law.tilt_avg]
    apply congrArg (fun z => z / _)
    apply Law.congr
    intro i
    rw [← Law.scale]
    apply Law.congr
    intro j
    rw [← ih ht]
    unfold level
    rw [← Real.exp_add]
    congr 1
    ring

end
end OddSpin.Boolean
