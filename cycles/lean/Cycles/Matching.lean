module
public import Cycles.Frame

@[expose] public section
namespace Cycles
noncomputable section
open Finset
open scoped Classical

/-- A bijection between finite regions, represented by its graph to allow
empty regions and different ambient sets. -/
structure Match {I J : Type} (S : Finset I) (T : Finset J) (R : I → J → Prop) : Prop where
  src : ∀ {i j}, R i j → i ∈ S
  tgt : ∀ {i j}, R i j → j ∈ T
  fwd : ∀ i ∈ S, ∃ j, R i j
  rev : ∀ j ∈ T, ∃ i, R i j
  inj : ∀ {i i' j}, R i j → R i' j → i = i'
  uniq : ∀ {i j j'}, R i j → R i j' → j = j'

namespace Match
variable {I J K : Type} {S : Finset I} {T : Finset J} {U : Finset K}
  {R : I → J → Prop} {Q : J → K → Prop}

def thenR (R : I → J → Prop) (Q : J → K → Prop) := fun i k => ∃ j, R i j ∧ Q j k
def diag (S : Finset I) := fun i j => i ∈ S ∧ i = j

theorem refl (S : Finset I) : Match S S (diag S) where
  src h := h.1
  tgt h := h.2 ▸ h.1
  fwd i hi := ⟨i,hi,rfl⟩
  rev i hi := ⟨i,hi,rfl⟩
  inj h k := h.2.trans k.2.symm
  uniq h k := h.2.symm.trans k.2

theorem symm (h : Match S T R) : Match T S (flip R) where
  src x := h.tgt x
  tgt x := h.src x
  fwd := h.rev
  rev := h.fwd
  inj x y := h.uniq x y
  uniq x y := h.inj x y

theorem trans (h : Match S T R) (q : Match T U Q) : Match S U (thenR R Q) where
  src ih := by obtain ⟨_,e,_⟩ := ih; exact h.src e
  tgt ih := by obtain ⟨_,_,e⟩ := ih; exact q.tgt e
  fwd i hi := by
    obtain ⟨j,hj⟩ := h.fwd i hi
    obtain ⟨k,hk⟩ := q.fwd _ (h.tgt hj)
    exact ⟨k,j,hj,hk⟩
  rev k hk := by
    obtain ⟨j,hj⟩ := q.rev k hk
    obtain ⟨i,hi⟩ := h.rev _ (q.src hj)
    exact ⟨i,j,hi,hj⟩
  inj h1 h2 := by
    obtain ⟨j,x,y⟩ := h1
    obtain ⟨j',x',y'⟩ := h2
    obtain rfl := q.inj y y'
    exact h.inj x x'
  uniq h1 h2 := by
    obtain ⟨j,x,y⟩ := h1
    obtain ⟨j',x',y'⟩ := h2
    obtain rfl := h.uniq x x'
    exact q.uniq y y'

theorem restrict (h : Match S T R) {S' : Finset I} {T' : Finset J}
    (hs : S' ⊆ S) (ht : T' ⊆ T) (hc : ∀ {i j}, R i j → (i ∈ S' ↔ j ∈ T')) :
    Match S' T' (fun i j => R i j ∧ i ∈ S') where
  src e := e.2
  tgt e := (hc e.1).mp e.2
  fwd i hi := by obtain ⟨j,e⟩ := h.fwd _ (hs hi); exact ⟨j,e,hi⟩
  rev j hj := by obtain ⟨i,e⟩ := h.rev _ (ht hj); exact ⟨i,e,(hc e).mpr hj⟩
  inj e f := h.inj e.1 f.1
  uniq e f := h.uniq e.1 f.1

def toFun (h : Match S T R) (i : S) : T :=
  ⟨(h.fwd i i.property).choose,h.tgt (h.fwd i i.property).choose_spec⟩

theorem related (h : Match S T R) (i : S) : R i (h.toFun i) :=
  (h.fwd i i.property).choose_spec

def equiv (h : Match S T R) : ↥S ≃ ↥T where
  toFun := h.toFun
  invFun := h.symm.toFun
  left_inv i := Subtype.ext (h.inj (h.symm.related (h.toFun i)) (h.related i))
  right_inv j := Subtype.ext (h.uniq (h.related (h.symm.toFun j)) (h.symm.related j))

theorem rel_equiv (h : Match S T R) (i : S) : R i (h.equiv i) := h.related i

theorem card (h : Match S T R) : S.card = T.card := by
  simpa using Fintype.card_congr h.equiv

theorem sum {A : Type} [AddCommMonoid A] (h : Match S T R) (f : I → A) (g : J → A)
    (he : ∀ {i j}, R i j → f i = g j) : ∑ i ∈ S, f i = ∑ j ∈ T, g j := by
  rw [← sum_attach S f,← sum_attach T g]
  exact (sum_congr rfl (fun i _ => he (h.rel_equiv i))).trans
    (h.equiv.sum_comp (fun j => g j.val))

theorem extend {T : Finset I} {R : I → I → Prop} [Fintype I]
    (h : Match S T R) : ∃ e : Equiv.Perm I, ∀ ⦃i j⦄, R i j → e i = j := by
  let e : Equiv.Perm I := h.equiv.extendSubtype
  refine ⟨e,?_⟩
  intro i j hij
  exact (h.equiv.extendSubtype_apply_of_mem i (h.src hij)).trans
    (h.uniq (h.rel_equiv _) hij)

theorem mem_iff {e : I ≃ J} (h : Match S T R)
    (he : ∀ ⦃i j⦄, R i j → e i = j) (i : I) : e i ∈ T ↔ i ∈ S := by
  constructor
  · intro hi
    obtain ⟨j,hj⟩ := h.rev _ hi
    exact e.injective (he hj) ▸ h.src hj
  · intro hi
    obtain ⟨j,hj⟩ := h.fwd _ hi
    rw [he hj]
    exact h.tgt hj

end Match
end
end Cycles
