module
public import UE.Repair

@[expose] public section
namespace UE.Repair
open Real Finset Filter Topology Function
open scoped Classical
noncomputable section
variable {V X : Type} {m k K D n : ℕ}

def hit (i : V) (r : Row V k) := ∃ j, r j = i
def hits (i : V) (z : Table V m k) := univ.filter fun e => hit i (z e)
def overlay (i : V) (y z : Table V m k) : Table V m k :=
  fun e => if hit i (z e) then z e else y e

def support (y : Table V m k) (K : ℕ) (v : V) :=
  if h : Free y K v then h.choose else ∅

theorem supp_small (y : Table V m k) (K : ℕ) (v : V) : (support y K v).card ≤ K := by
  unfold support
  split
  next h => exact h.choose_spec.1
  simp

def bad (i : V) (y : Table V m k) (K : ℕ) (r : Row V k) :=
  ∃ j, r j = i ∧ ∀ l, l ≠ j → r l ≠ i ∧ ¬ Free y K (r l)

def clash (i : V) (H : V → Finset V) (z : Table V m k) :=
  ∃ e f j h p l, j ≠ h ∧ p ≠ l ∧ (e ≠ f ∨ h ≠ l) ∧ z e j = i ∧ z f p = i ∧ z f l ∈ H (z e h)

def repeatAt (i : V) (z : Table V m k) := ∃ e j h, j ≠ h ∧ z e j = i ∧ z e h = i

end
end UE.Repair
