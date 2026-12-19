module
public import Occupy.Batch

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {I J C D : Type} [Fintype I] [Fintype J] [Fintype C] [Fintype D]
variable [DecidableEq I] [DecidableEq J] [DecidableEq C] [DecidableEq D]

/-- Multiplicity of a color and all wirings respecting two colorings. -/
def pop (f : I → C) (c : C) := (univ.filter fun i => f i = c).card

def box (f : I → C) (g : J → C) :=
  univ.filter (fun e : I ≃ J => ∀ i, g (e i) = f i)

omit [Fintype C] [DecidableEq I] in
theorem pop_sum (f : I → C) (c : C) :
    pop f c = ∑ i, if f i = c then 1 else 0 := card_filter _ _

omit [Fintype C] [DecidableEq I] in
theorem pop_fiber (f : I → C) (c : C) :
    Fintype.card {i // f i = c} = pop f c := Fintype.card_subtype _

omit [Fintype C] [DecidableEq I] [DecidableEq J] in
theorem pop_congr {f : I → C} {g : J → C} (e : I ≃ J) (h : ∀ i, g (e i) = f i) (c : C) :
    pop f c = pop g c := by
  simp only [pop_sum]
  exact Fintype.sum_equiv e _ _ fun i => by rw [h]

omit [Fintype C] in
@[simp] theorem in_box {f : I → C} {g : J → C} {e : I ≃ J} :
    e ∈ box f g ↔ ∀ i, g (e i) = f i := by simp [box]

omit [Fintype C] [Fintype I] [Fintype J] [DecidableEq C] [DecidableEq I] [DecidableEq J] in
theorem apply_fiber {f : I → C} {g : J → C}
    (e : ∀ c, {i // f i = c} ≃ {j // g j = c}) (i : I) (c : C) (h : f i = c) :
    Equiv.ofFiberEquiv e i = (e c ⟨i,h⟩).val := by subst c; rfl

theorem box_card {f : I → C} {g : J → C} (h : ∀ c, pop f c = pop g c) :
    (box f g).card = ∏ c, (pop f c).factorial := by
  let T (c : C) := {i // f i = c} ≃ {j // g j = c}
  have hh (c : C) : Fintype.card (T c) = (pop f c).factorial := by
    let e : T c := Fintype.equivOfCardEq (by rw [pop_fiber,pop_fiber,h])
    exact (Fintype.card_equiv e).trans (congrArg _ (pop_fiber _ _))
  simp_rw [← hh]
  rw [← Fintype.card_pi,← card_univ]
  symm
  refine card_bij (fun e _ => Equiv.ofFiberEquiv e) ?_ ?_ ?_
  · intro e _
    exact in_box.mpr fun i => (e (f i) ⟨i,rfl⟩).property
  · intro e _ e' _ h
    funext c
    apply Equiv.ext
    intro i
    apply Subtype.ext
    rw [← apply_fiber e i.val c i.property,← apply_fiber e' i.val c i.property,h]
  · intro e he
    have hg := in_box.mp he
    let E (c : C) : T c := {
      toFun := fun i => ⟨e i,(hg i).trans i.property⟩
      invFun := fun j => ⟨e.symm j, by rw [← hg,Equiv.apply_symm_apply,j.property]⟩
      left_inv := fun i => by ext; simp
      right_inv := fun j => by ext; simp
    }
    exact ⟨E,mem_univ _,rfl⟩

theorem box_pos {f : I → C} {g : J → C} (h : ∀ c, pop f c = pop g c) :
    0 < (box f g).card := by
  rw [box_card h]
  exact prod_pos fun _ _ => Nat.factorial_pos _
end
end Occupy
