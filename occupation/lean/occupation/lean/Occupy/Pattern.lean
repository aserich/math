module
public import Occupy.Insert
public import Occupy.Masks

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section

abbrev Edge (n d m k : ℕ) := Ports n d × Ports m k
abbrev Pattern (n d m k : ℕ) := Finset (Edge n d m k)

variable {n d m k l h L M j : ℕ}
variable {T U V : Pattern n d m k} {a b : Edge n d m k}

/-- Distinct vertex sets on both sides. -/
def apart (T U : Pattern n d m k) :=
  ∀ a ∈ T, ∀ b ∈ U, a.1.1 ≠ b.1.1 ∧ a.2.1 ≠ b.2.1

theorem apart.symm (h : apart T U) : apart U T := by
  intro b hb a ha
  exact ⟨(h a ha b hb).1.symm,(h a ha b hb).2.symm⟩

theorem apart.mono (h : apart T U) {T' U' : Pattern n d m k}
    (ht : T' ⊆ T) (hu : U' ⊆ U) : apart T' U' :=
  fun a ha b hb => h a (ht ha) b (hu hb)

theorem apart.disjoint (h : apart T U) : Disjoint T U :=
  disjoint_left.mpr fun a ha hb => (h a ha a hb).1 rfl

@[simp] theorem apart_union : apart (T∪U) V ↔ apart T V ∧ apart U V := by
  simp only [apart,forall_mem_union]

@[simp] theorem apart_nil (U : Pattern n d m k) : apart ∅ U := by simp [apart]

theorem apart.valid {C : Type} {f : Ports n d → C} {g : Ports m k → C}
    (h : apart T U) (ht : Valid T f g) (hu : Valid U f g) : Valid (T ∪ U) f g := by
  constructor
  · intro p hp q hq he
    rcases mem_union.mp hp with hp|hp <;> rcases mem_union.mp hq with hq|hq
    · exact ht.left hp hq he
    · exact absurd (congrArg Prod.fst he) (h _ hp _ hq).1
    · exact absurd (congrArg Prod.fst he) (h.symm _ hp _ hq).1
    · exact hu.left hp hq he
  · intro p hp q hq he
    rcases mem_union.mp hp with hp|hp <;> rcases mem_union.mp hq with hq|hq
    · exact ht.right hp hq he
    · exact absurd (congrArg Prod.fst he) (h _ hp _ hq).2
    · exact absurd (congrArg Prod.fst he) (h.symm _ hp _ hq).2
    · exact hu.right hp hq he
  · simp only [agrees,forall_mem_union]
    exact ⟨ht.colors,hu.colors⟩

/-- At most two incident edges at a vertex. -/
def atMostTwo {I J : Type} (p : I → J) (S : Finset I) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, p a = p b → p a = p c → a ≠ b → a ≠ c → b = c

theorem atMostTwo.join {I J : Type} [DecidableEq I] {p : I → J} {S T : Finset I}
    (h : atMostTwo p S) (g : atMostTwo p T) (hd : ∀ a ∈ S, ∀ b ∈ T, p a ≠ p b) :
    atMostTwo p (S ∪ T) := by
  intro a ha b hb c hc hab hac ab ac
  rcases mem_union.mp ha with ha | ha
  · exact h a ha b ((mem_union.mp hb).resolve_right (fun k => hd _ ha _ k hab))
      c ((mem_union.mp hc).resolve_right (fun k => hd _ ha _ k hac)) hab hac ab ac
  exact g a ha b ((mem_union.mp hb).resolve_left (fun k => hd _ k _ ha hab.symm))
    c ((mem_union.mp hc).resolve_left (fun k => hd _ k _ ha hac.symm)) hab hac ab ac

structure Thin (T : Pattern n d m k) : Prop where
  left : atMostTwo (fun p => p.1.1) T
  right : atMostTwo (fun p => p.2.1) T

theorem Thin.join (h : Thin T) (g : Thin U) (hd : apart T U) : Thin (T ∪ U) :=
  ⟨h.left.join g.left (fun a ha b hb => (hd a ha b hb).1),
   h.right.join g.right (fun a ha b hb => (hd a ha b hb).2)⟩

theorem Thin.nil : Thin (∅ : Pattern n d m k) := by constructor <;> simp [atMostTwo]
end
end Occupy
