module
public import Erasure.Regular

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {n k d m : ℕ} {v : Fin k → Fin d} {w : Fin k → Fin m}
    {σ : Matching n k} {ε a b : ℝ} {x y : Words n d}
open scoped Classical

abbrev Mask (n d : ℕ) := Fin n × Fin d → Bool
abbrev Data (n d : ℕ) := Fin n → Fin d → Option Bool

def erased (y : Data n d) : Mask n d := fun i => (y i.1 i.2).isNone

def received (x : Words n d) (s : Mask n d) : Data n d :=
  fun i j => if s (i,j) then none else some (x i j)

theorem erased_received (x : Words n d) (s : Mask n d) : erased (received x s) = s := by
  ext i
  cases h : s i <;> simp [erased,received,h]

def clear (n d : ℕ) : Words n d := fun _ _ => false

def agrees (x y : Words n d) (s : Mask n d) :=
  ∀ i, s i = false → x i.1 i.2 = y i.1 i.2

theorem received_iff (x y : Words n d) (s : Mask n d) :
    received x s = received y s ↔ agrees x y s := by
  constructor
  · intro h i hi
    have := congrFun (congrFun h i.1) i.2
    simpa [received,hi] using this
  intro h
  funext i j
  by_cases ht : s (i,j) = false
  · simp [received,h (i,j) ht]
  simp [received,Bool.eq_true_of_not_eq_false ht]

theorem clear_solution (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k) :
    clear n d ∈ solutions v w σ := by
  rw [solutions,mem_filter]; exact ⟨mem_univ _,fun _ _ => by simp [clear,bit]⟩

theorem plus_solution (hx : x ∈ solutions v w σ) (hy : y ∈ solutions v w σ) :
    translate x y ∈ solutions v w σ := by
  simp only [solutions,mem_filter,mem_univ,true_and] at hx hy ⊢
  intro i r
  let row := fun (t : Words n d) j => t (σ (i,j)).1 (v (σ (i,j)).2)
  change wordSign (atCheck w r) (addWord (row x) (row y)) = 1
  rw [additive]
  exact (congrArg₂ (· * ·) (hx i r) (hy i r)).trans (one_mul _)

/-- Subcode supported on erased positions, including the zero word. -/
def hidden (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k) (s : Mask n d) :=
  (solutions v w σ).filter fun z => agrees z (clear n d) s

variable {s : Mask n d}

theorem mem_hidden :
    x ∈ hidden v w σ s ↔ x ∈ solutions v w σ ∧ ∀ i, s i = false → x i.1 i.2 = false :=
  mem_filter

theorem zero_mem (v : Fin k → Fin d) (w : Fin k → Fin m) (σ : Matching n k) (s : Mask n d) :
    clear n d ∈ hidden v w σ s := mem_hidden.mpr ⟨clear_solution _ _ _,fun _ _ => rfl⟩

theorem hide_sum (hx : x ∈ hidden v w σ s) (hy : y ∈ hidden v w σ s) :
    translate x y ∈ hidden v w σ s := by
  obtain ⟨ha,hb⟩ := mem_hidden.mp hx
  obtain ⟨hc,hd⟩ := mem_hidden.mp hy
  refine mem_hidden.mpr ⟨plus_solution ha hc,fun i hi => ?_⟩
  change (x i.1 i.2 ^^ y i.1 i.2) = false
  rw [hb i hi,hd i hi]; rfl

theorem sum_self (x y : Words n d) : translate x (translate x y) = y :=
  funext fun _ => word_self _ _


end
end OnePool.Erasure
