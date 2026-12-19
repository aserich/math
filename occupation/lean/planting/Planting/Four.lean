module
public import Planting.Statement

@[expose] public section
namespace Occupy.Dual
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d h L : ℕ} {A : Batch r s d}
variable {e : Ports n d ≃ Ports m k} {i j : Fin n} {u v w : Fin m}

def row (G : Graph n m) (i : Fin n) := univ.filter (fun u => G i u = true)

@[simp] theorem mem_row {G : Graph n m} : u ∈ row G i ↔ G i u = true :=
  by simp [row]

theorem row_mem : u ∈ row (adj e) i ↔ ∃ x, toNode e i x = u := by
  rw [mem_row,adj_iff]

theorem digits (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

theorem two_values {α : Type} (f : ZMod 2 → α) (h : f 0 ≠ f 1) :
    Function.Injective f := by
  intro x y he
  rcases digits x with rfl|rfl <;> rcases digits y with rfl|rfl <;>
    first | rfl | exact absurd he h | exact absurd he.symm h

theorem swaps {a b : Fin d} (h : i ≠ j) (ha : toNode e i a = u) (hb : toNode e j b = u) :
    (e (i,a)).2 ≠ (e (j,b)).2 :=
  fun hx => h (congrArg Prod.fst (e.injective (Prod.ext (ha.trans hb.symm) hx)))

/-- Two variables adjacent to the same two distinct constraints give an assigned
four-cycle. Record a witness meeting the first variable at the second constraint. -/
theorem four (hij : i ≠ j) (huv : u ≠ v)
    (hiu : u ∈ row (adj e) i) (hiv : v ∈ row (adj e) i)
    (hju : u ∈ row (adj e) j) (hjv : v ∈ row (adj e) j) :
    ∃ T ∈ short n d m k 2, assigned T e ∧
      (∃ p ∈ T, p.1.1 = i ∧ p.2.1 = v) ∧ (∀ p ∈ T, p.2.1 = u ∨ p.2.1 = v) := by
  obtain ⟨a,ha⟩ := row_mem.mp hiu
  obtain ⟨b,hb⟩ := row_mem.mp hiv
  obtain ⟨c,hc⟩ := row_mem.mp hju
  obtain ⟨f,hf⟩ := row_mem.mp hjv
  have ab : a ≠ b := fun he => huv (ha.symm.trans (he ▸ hb))
  have fc : f ≠ c := fun he => huv (hc.symm.trans (he ▸ hf))
  let X : Rep n d m k 2 := fun z =>
    if z = 0 then ((i,a,b),(u,(e (i,a)).2,(e (j,c)).2))
    else ((j,f,c),(v,(e (j,f)).2,(e (i,b)).2))
  have H : X.Sane := by
    refine ⟨two_values _ ?_,two_values _ ?_,?_,?_⟩
    · simpa [Rep.v,X] using hij
    · simpa [Rep.u,X] using huv
    · intro z
      rcases digits z with rfl|rfl <;> simp [Rep.x,Rep.y,X,ab,fc]
    · intro z
      rcases digits z with rfl|rfl
      · simpa [Rep.z,Rep.w,X] using swaps hij ha hc
      simpa [Rep.z,Rep.w,X] using swaps hij.symm hf hb
  have two : (1:ZMod 2) + 1 = 0 := by decide
  refine ⟨X.edges,in_short.mpr (H.circuit.short_iff.mpr le_rfl),?_,
    ⟨X.back 1, X.back_mem 1,?_⟩,?_⟩
  · intro p hp
    obtain ⟨z,rfl|rfl⟩ := Rep.mem_edges.mp hp <;> rcases digits z with rfl|rfl <;>
      simp only [Rep.back, Rep.out,Rep.v,Rep.u,Rep.z,Rep.w,Rep.x,Rep.y,X,
        zero_add,two,ite_true,one_ne_zero,ite_false] <;> apply Prod.ext
    all_goals first | exact ha | exact hf | exact hc | exact hb | rfl
  · simp [Rep.back,Rep.v,Rep.u,X,two]
  intro p hp
  obtain ⟨z,rfl|rfl⟩ := Rep.mem_edges.mp hp <;> rcases digits z with rfl|rfl <;>
    simp [Rep.back,Rep.out,Rep.u,X]

end
end Occupy.Dual
