module

public import Capacity.Shortening

/-! Row and column weights of the binary matrix itself. -/
@[expose] public section
namespace Capacity
noncomputable section

namespace Net
variable {ι : Type} (N : Net ι) (K : N.Keys) (i : ι)

/-- The bits read at a check even have pairwise distinct lift coordinates. -/
theorem different_sites (hd : 2 ≤ N.depth) (l : N.Loc) (j : Fin (N.P.n i)) :
    Function.Injective (fun p ↦ (N.index K i l j p).1.2) := by
  have he (p : Port) : (N.index K i l j p).1.2 ∈ N.H.branch 2 l.2 (N.P.atRow i j p) := by
    let a := (j,p.2)
    let g := N.H.go (N.P.finish i p.1 a) l.2
    exact N.H.inside 1 l.2 (N.P.finish i p.1 a) (N.P.start i p.1 ((K g).2 i - a))
      (N.P.cross i p.1 _ _).symm (N.H.tip 0 _ _)
  intro p q hp
  dsimp only at hp
  by_contra hn
  have hs := N.H.apart hd l.2 _ _ ((N.P.atRow_inj i j).ne hn)
  exact Set.disjoint_left.mp hs (he p) (by rw [hp];exact he q)

theorem index_inj (hd : 2 ≤ N.depth) (l : N.Loc) (j : Fin (N.P.n i)) :
    Function.Injective (N.index K i l j) :=
  fun _ _ he ↦ N.different_sites K i hd l j (congrArg (fun x ↦ x.1.2) he)

abbrev Check := N.Loc × Fin (N.P.n i)

def hits (r : N.Check i) (x : N.Domain i) := ∃ p,N.index K i r.1 r.2 p = x

theorem row_weight (hd : 2 ≤ N.depth) (r : N.Check i) :
    Nat.card {x // N.hits K i r x} = 32 := by
  let f : Port → {x // N.hits K i r x} := fun p ↦ ⟨_,p,rfl⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ he ↦ N.index_inj K i hd _ _ (congrArg Subtype.val he),?_⟩
    rintro ⟨_,p,rfl⟩
    exact ⟨p,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_eq_fintype_card]
  simp [Port]

def destination (l : N.Loc) (q : Bool) (a : N.P.Label i) : N.Check i :=
  let v := N.forward K i q (l,a)
  (v.1,v.2.1)

theorem at_destination (l : N.Loc) (q : Bool) (a : N.P.Label i) :
    N.index K i (N.destination K i l q a).1 (N.destination K i l q a).2
      (q,(N.forward K i q (l,a)).2.2) = (l,N.pick i q a) := by
  change (fun u : N.Slot i ↦ (u.1,N.pick i q u.2))
    (N.reverse K i q (N.forward K i q (l,a))) = _
  rw [reverse_forward]

theorem column_weight (hd : 2 ≤ N.depth) (l : N.Loc) (b : N.Leaf i) (q : Bool)
    (ht : ∀ t a,N.pick i t a = b → t = q) :
    Nat.card {r // N.hits K i r (l,b)} = Fintype.card {a // N.pick i q a = b} := by
  let f : {a // N.pick i q a = b} → {r // N.hits K i r (l,b)} :=
    fun a ↦ ⟨N.destination K i l q a.val,⟨_,(N.at_destination K i l q a.val).trans
      (by rw [a.property])⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a a' he
      have hh := congrArg Subtype.val he
      change N.destination K i l q a.val = N.destination K i l q a'.val at hh
      have h := N.at_destination K i l q a.val
      rw [hh,a.property] at h
      have h' := N.at_destination K i l q a'.val
      rw [a'.property] at h'
      have hi := N.index_inj K i hd _ _ (h.trans h'.symm)
      have hx := congrArg Prod.fst hh
      have hy := congrArg Prod.snd hh
      have hz := congrArg Prod.snd hi
      have hd' : N.forward K i q (l,a.val) = N.forward K i q (l,a'.val) :=
        Prod.ext hx (Prod.ext hy hz)
      exact Subtype.ext (congrArg Prod.snd ((N.wire K i q).injective hd'))
    rintro ⟨⟨l',j⟩,⟨t,k⟩,hx⟩
    change ((N.reverse K i t (l',j,k)).1,N.pick i t (N.reverse K i t (l',j,k)).2) = (l,b) at hx
    have hu := congrArg Prod.snd hx
    dsimp only at hu
    obtain rfl := ht t _ hu
    refine ⟨⟨_,hu⟩,Subtype.ext ?_⟩
    have hl := congrArg Prod.fst hx
    dsimp only at hl
    change N.destination K i l t (N.reverse K i t (l',j,k)).2 = (l',j)
    rw [← hl,destination]
    simp
  rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_eq_fintype_card]

theorem visible_weight (hd : 2 ≤ N.depth) (l : N.Loc) (j : Fin (N.P.n i)) :
    Nat.card {r // N.hits K i r (l,.inl j)} = 16 := by
  refine (N.column_weight K i hd l _ true ?_).trans (N.visible_slots i j)
  intro q a h
  cases q <;> simp_all [pick]

theorem hidden_weight (hd : 2 ≤ N.depth) (l : N.Loc) (j : Fin (N.P.k i)) :
    Nat.card {r // N.hits K i r (l,.inr j)} = 16*N.P.d := by
  refine (N.column_weight K i hd l _ false ?_).trans (N.hidden_slots i j)
  intro q a h
  cases q <;> simp_all [pick]

/-- Degrees count distinct neighbors in the binary parity matrix. -/
structure Regular (d : ℕ) : Prop where
  rows : ∀ i r,Nat.card {x // N.hits K i r x} = 32
  visible : ∀ i l j,Nat.card {r // N.hits K i r (l,.inl j)} = 16
  punctured : ∀ i l j,Nat.card {r // N.hits K i r (l,.inr j)} = 16*d

theorem regular (hd : 2 ≤ N.depth) : N.Regular K N.P.d :=
  ⟨fun i ↦ N.row_weight K i hd,fun i ↦ N.visible_weight K i hd,fun i ↦ N.hidden_weight K i hd⟩

end Net
end
end Capacity

