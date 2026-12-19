module
public import OddSpin.TapeMass

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # A regular finite fan with N children at every retained vertex
Leaf addresses furnish a deterministic tree on which we sample the
spin array. The list ends with the independent thermal cut at one. -/
open Set
variable {N n : ℕ} {u m : ℝ} {ms : List ℝ}

/-- The current exponent u and the remaining cuts ending at 1. -/
def Ladder : ℝ → List ℝ → Prop
  | u, [] => u = 1
  | u, m::ms => u < m ∧ Ladder m ms

lemma Ladder.levels (h : Ladder u ms) : Levels u ms := by
  induction ms generalizing u with
  | nil => exact h
  | cons m ms ih => exact ⟨h.1.le,ih h.2⟩

lemma Ladder.first (h : Ladder u ms) {a : ℝ} (ha : a ∈ ms) : u < a := by
  induction ms generalizing u with
  | nil => simp at ha
  | cons m ms ih =>
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h.1
    exact h.1.trans (ih h.2 ha)

def Address (N : ℕ) : List ℝ → Type
  | [] => Unit
  | _::ms => Fin N × Address N ms

instance address_finite (N : ℕ) : ∀ ms, Fintype (Address N ms)
  | [] => inferInstanceAs (Fintype Unit)
  | _::ms =>
    letI := address_finite N ms
    inferInstanceAs (Fintype (Fin N × Address N ms))

instance address_any (N : ℕ) [NeZero N] : ∀ ms, Nonempty (Address N ms)
  | [] => ⟨()⟩
  | _::ms => ⟨(0,Classical.choice (address_any N ms))⟩

def addr (m : ℝ) (i : Fin N) (x : Address N ms) : Address N (m::ms) := (i,x)

def fork : (u : ℝ) → {ms : List ℝ} → Address N ms → Address N ms → ℝ
  | u, [], _, _ => u
  | u, m::_, (i,x), (j,y) => if i=j then fork m x y else u

lemma fork_bounds (h : Ladder u ms) (x y : Address N ms) : fork u x y ∈ Icc u 1 := by
  induction ms generalizing u with
  | nil => exact ⟨le_rfl, h.levels.le⟩
  | cons m ms ih =>
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    rw [fork]; split
    · exact ⟨h.1.le.trans (ih h.2 x y).1,(ih h.2 x y).2⟩
    exact ⟨le_rfl,h.levels.le⟩

lemma fork_eq (h : Ladder u ms) (x y : Address N ms) : fork u x y = 1 ↔ x=y := by
  induction ms generalizing u with
  | nil => cases x; cases y; exact iff_of_true (show u=1 from h) rfl
  | cons m ms ih =>
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    have hu : u < 1 := h.1.trans_le (Ladder.levels h.2).le
    rw [fork]
    change _ ↔ ((i,x) : Fin N × Address N ms) = (j,y)
    split
    · next he => simp [he,ih h.2]
    next he => simp [he,hu.ne]

lemma fork_comm (u : ℝ) (x y : Address N ms) : fork u x y = fork u y x := by
  induction ms generalizing u with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    simp only [fork,eq_comm (a:=i),ih _ x y]

lemma fork_ultra (h : Ladder u ms) (x y z : Address N ms) :
    min (fork u x y) (fork u y z) ≤ fork u x z := by
  induction ms generalizing u with
  | nil => exact min_le_left _ _
  | cons m ms ih =>
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    obtain ⟨k,z⟩ := z
    have hp := (fork_bounds h (addr m i x) (addr m k z)).1
    by_cases h₁ : i=j
    · by_cases h₂ : j=k
      · simp only [fork,ite_eq_left h₁,ite_eq_left h₂,ite_eq_left (h₁.trans h₂)]
        exact ih h.2 x y z
      apply le_trans (min_le_right _ _)
      rw [fork,ite_eq_right h₂]
      exact hp
    apply le_trans (min_le_left _ _)
    rw [fork,ite_eq_right h₁]
    exact hp


end
end OddSpin.Layer
