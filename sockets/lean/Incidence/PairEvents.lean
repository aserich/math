module
public import Sockets.Wiring

@[expose] public section
open Selection Finset Filter Topology Real Sockets
open scoped Classical
noncomputable section
namespace Codes.Simple.ParallelPairs

variable {Y : Type} {n k d m j : ℕ} {tag : Fin k → Y}
  {v : Fin k → Fin d} {w : Fin k → Fin m}


/-- Index unordered pairs of ports of the same check by increasing port numbers.
The two ports need not lie in the same pool. -/
abbrev Ports (w : Fin k → Fin m) :=
  {p : Fin k × Fin k // p.1 < p.2 ∧ w p.1 = w p.2}
abbrev Occ (n : ℕ) (w : Fin k → Fin m) := Fin n × Ports w

def first (p : Occ n w) : Wire n k := (p.1, p.2.val.1)
def second (p : Occ n w) : Wire n k := (p.1, p.2.val.2)
theorem distinct (p : Occ n w) : first p ≠ second p :=
  fun h => p.2.property.1.ne (congrArg Prod.snd h)
def owner (v : Fin k → Fin d) (x : Wire n k) : Fin n × Fin d := (x.1,v x.2)
def events (v : Fin k → Fin d) (w : Fin k → Fin m) (e : Design n tag) :=
  univ.filter (fun p : Occ n w => owner v (e.val (first p)) = owner v (e.val (second p)))
theorem mem_events {p : Occ n w} {e : Design n tag} : p ∈ events v w e ↔
    owner v (e.val (first p)) = owner v (e.val (second p)) := by simp [events]

def seen (A : Finset (Occ n w)) := A.image Prod.fst
def regular (A : Finset (Occ n w)) := Set.InjOn Prod.fst (A : Set (Occ n w))

def weight (tag : Fin k → Y) (v : Fin k → Fin d) (A : Finset (Occ n w)) :=
  (wireLaw n tag).E (fun e => if A ⊆ events v w e then 1 else 0)

def averageHit (tag : Fin k → Y) (v : Fin k → Fin d) (A : Finset (Occ n w)) (x y : Wire n k) :=
  (wireLaw n tag).E (fun e => if A ⊆ events v w e ∧ owner v (e.val x) = owner v (e.val y)
    then 1 else 0)

variable (tag v) (A : Finset (Occ n w))
theorem weight_nn : 0 ≤ weight tag v A :=
  (wireLaw n tag).nonneg fun _ => by split <;> simp

theorem hit_eq (p : Occ n w) :
    averageHit tag v A (first p) (second p) = weight tag v (insert p A) := by
  apply Selection.Dist.eq
  intro e
  simp [insert_subset_iff,mem_events,and_comm]

theorem hit_flip (x y : Wire n k) : averageHit tag v A x y = averageHit tag v A y x := by
  apply Selection.Dist.eq
  intro e
  simp only [eq_comm (a:=owner v (e.val x)) (b:=owner v (e.val y))]

theorem hit_invariant {x y : Wire n k} (g : Design n tag)
    (hg : ∀ p ∈ A, g.val (first p) = first p ∧ g.val (second p) = second p) :
    averageHit tag v A (g.val x) (g.val y) = averageHit tag v A x y := by
  unfold averageHit wireLaw shuffle
  rw [← Selection.Dist.uniform_comp (Equiv.mulRight g) (fun e =>
    if A ⊆ events v w e ∧ owner v (e.val x) = owner v (e.val y) then (1:ℝ) else 0)]
  apply Selection.Dist.eq
  intro e
  have he : A ⊆ events v w (e * g) ↔ A ⊆ events v w e := by
    have hu (p) (hp : p ∈ A) : p ∈ events v w (e*g) ↔ p ∈ events v w e := by
      rw [mem_events,mem_events,deck_mul,deck_mul,(hg p hp).1,(hg p hp).2]
    exact ⟨fun h _ hp => (hu _ hp).mp (h hp),fun h _ hp => (hu _ hp).mpr (h hp)⟩
  simp only [Function.comp_apply, Equiv.coe_mulRight,he,deck_mul]

theorem hit_all {Z : Type} (I : Finset Z) (f g : Z → Wire n k) :
    ∑ i ∈ I, averageHit tag v A (f i) (g i) =
    (wireLaw n tag).E (fun e => if A ⊆ events v w e then
      (((I.filter fun i => owner v (e.val (f i)) = owner v (e.val (g i))).card):ℝ)
      else 0) := by
  unfold averageHit
  rw [← Selection.Dist.sum]
  apply Selection.Dist.eq
  intro e
  by_cases he : A ⊆ events v w e
  · simp [he]
  simp [he]
end Codes.Simple.ParallelPairs
