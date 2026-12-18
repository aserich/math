module
public import Sockets.GainBudget

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}

inductive Row (Q : Type) (k : ℕ)
| empty
| live
| tests (D : Fin k → Rate Q)

abbrev Sheet (Q : Type) (k n : ℕ) := Fin n → Row Q k

namespace Row

def active : Row Q k → Bool
  | live => true
  | _ => false

def idle : Row Q k → Bool
  | empty => true
  | _ => false

def test : Row Q k → Fin k → Rate Q
  | tests D => D
  | _ => vacant Q k

def extra : Row Q k → Fin k → Rate Q
  | live => 0
  | h => h.test

def Legal (R : Row Q k) (b : ℝ) : Prop := ∀ i, Block (R.test i) b

theorem legal_empty (hb : 1 ≤ b) : Legal (.empty : Row Q k) b := fun _ => blank hb
theorem legal_live (hb : 1 ≤ b) : Legal (.live : Row Q k) b := fun _ => blank hb

@[simp] theorem active_iff (R : Row Q k) : R.active ↔ R = .live := by cases R <;> simp [active]
@[simp] theorem idle_iff (R : Row Q k) : R.idle ↔ R = .empty := by cases R <;> simp [idle]

theorem inactive (R : Row Q k) (h : R ≠ .live) : R.extra = R.test := by
  cases R <;> first | rfl | exact (h rfl).elim

end Row

variable {A B' : Sheet Q k n}

def Legal (A : Sheet Q k n) (b : ℝ) := ∀ r, (A r).Legal b
def liveSet (A : Sheet Q k n) := univ.filter fun r => (A r).active
def free (A : Sheet Q k n) := univ.filter fun r => (A r).idle

@[simp] theorem mem_live : r ∈ liveSet A ↔ A r = .live := by simp [liveSet]
@[simp] theorem mem_free : r ∈ free A ↔ A r = .empty := by simp [free]

def cold (Q : Type) (k : ℕ) (I : Finset (Fin n)) : Sheet Q k n :=
  fun i => if i ∈ I then .live else .empty

theorem legal_cold (I : Finset (Fin n)) (hb : 1 ≤ b) :
    Legal (cold Q k I) b := by
  intro i
  unfold cold
  split
  · exact Row.legal_live hb
  exact Row.legal_empty hb

@[simp] theorem live_cold (Q : Type) (k : ℕ) (I : Finset (Fin n)) :
    liveSet (cold Q k I) = I := by
  ext i
  simp [cold]

@[simp] theorem free_cold (Q : Type) (k : ℕ) (I : Finset (Fin n)) :
    free (cold Q k I) = Iᶜ := by
  ext i
  simp [cold]

theorem Legal.replace (h : Legal A b) (r : Fin n) {R : Row Q k} (hr : R.Legal b) :
    Legal (Function.update A r R) b := by
  intro z
  by_cases e : z=r
  · rw [e,Function.update_self]
    exact hr
  rw [Function.update_of_ne e]
  exact h z

theorem free_fill (A : Sheet Q k n) (r : Fin n) {R : Row Q k} (hR : R ≠ .empty) :
    free (Function.update A r R) = (free A).erase r := by
  ext z
  by_cases e : z=r
  · simp [e,hR]
  simp [e]

def testRow (D : Fin k → Rate Q) : Rate (Config Q k) :=
  stack fun i => pull (D i) (fun v => v i)

theorem testRow_block (hb : 1 ≤ b) (h : ∀ i, Block (D i) b) :
    Block (testRow D) (b^k) := stack_block hb fun i => (h i).map _

@[simp] theorem stack_blank (Q : Type) (k : ℕ) : stack (vacant Q k) = skipObs := by
  induction k with
  | zero => rw [stack_nil]
  | succ k ih =>
    rw [stack_next]
    exact (skip_together _).trans ih

@[simp] theorem testRow_blank (Q : Type) (k : ℕ) : testRow (vacant Q k) = skipObs :=
  stack_blank (Config Q k) k

def rowChannel (K : Rate (Config Q k)) : Row Q k → Rate (Config Q k)
  | .live => K
  | .empty => skipObs
  | .tests D => testRow D

theorem row_inactive {R : Row Q k} (h : R ≠ .live) (K : Rate (Config Q k)) :
    rowChannel K R = testRow R.test := by
  cases R with
  | live => exact (h rfl).elim
  | empty => exact (testRow_blank Q k).symm
  | tests _ => rfl

def roof (k : ℕ) (b : ℝ) := b^(k+1)

theorem roof_ge (k : ℕ) (hb : 1 ≤ b) : b ≤ roof k b := by
  rw [roof,pow_succ]
  exact le_mul_of_one_le_left (zero_le_one.trans hb) (one_le_pow₀ hb)

theorem row_block {R : Row Q k} (h : R.Legal b) {K : Rate (Config Q k)} (s : Block K b) :
    Block (rowChannel K R) (roof k b) := by
  by_cases e : R = .live
  · rw [e]
    exact s.wider (roof_ge k s.ge)
  rw [row_inactive e]
  exact (testRow_block s.ge h).wider (pow_le_pow_right₀ s.ge (by omega))
end
end Sockets

