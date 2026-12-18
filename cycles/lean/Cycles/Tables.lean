module
public import Cycles.Near

@[expose] public section
namespace Cycles
noncomputable section
open Finset
open scoped Classical

variable {I J C : Type} {d M : ℕ}

theorem region_size [Fintype I] (A : I → I → Prop) (x : I)
    (h : ∀ i, (univ.filter (A i)).card ≤ d) (r : ℕ) :
    (region A x r).card ≤ (d+1)^r := by
  induction r with
  | zero =>
    have he : region A x 0 = {x} := by
      ext i; rw [mem_region,mem_singleton]
      exact ⟨fun e => e.zero.symm,fun e => by rw [e]; exact .self _⟩
    simp [he]
  | succ r ih =>
    let S := region A x r
    let N := fun i => univ.filter (A i)
    have sub : region A x (r+1) ⊆ S ∪ S.biUnion N := by
      intro i hi
      cases mem_region.mp hi with
      | self => exact mem_union_left _ (mem_region.mpr (.self _))
      | hop he e => exact mem_union_right _ (mem_biUnion.mpr
          ⟨_,mem_region.mpr he,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    have hb := S.card_biUnion_le_card_mul N d (fun i _ => h i)
    rw [pow_succ]
    exact (Nat.add_le_add ih (hb.trans (Nat.mul_le_mul_right _ ih))).trans
      (by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm])

/-- Coding of a bounded-size rooted, pair-labelled structure. -/
abbrev Table (M : ℕ) (C : Type) := Fin M × Finset (Fin M) × (Fin M × Fin M → Option C)

namespace Table
variable {S : Finset I} {T : Finset J} {x : I} {y : J}
  (hx : x ∈ S) (hs : S.card ≤ M) (c : I → I → C)

def index (hs : S.card ≤ M) : ↥S ↪ Fin M :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa))

def number (hx : x ∈ S) (hs : S.card ≤ M) (i : I) :=
  if hi : i ∈ S then index hs ⟨i,hi⟩ else index hs ⟨x,hx⟩

theorem number_inj {i j : I} (hi : i ∈ S) (hj : j ∈ S)
    (he : number hx hs i = number hx hs j) : i = j := by
  simp only [number,dite_eq_left hi,dite_eq_left hj] at he
  exact congrArg Subtype.val ((index hs).injective he)

def code (hx : x ∈ S) (hs : S.card ≤ M) (c : I → I → C) : Table M C :=
  let a := number hx hs
  let p := fun z : ↥S × ↥S => (a z.1.val,a z.2.val)
  (a x, S.image a, Function.extend p
    (fun z => some (c z.1.val z.2.val)) (fun _ => none))

theorem read {i j : I} (hi : i ∈ S) (hj : j ∈ S) :
    (code hx hs c).2.2 (number hx hs i,number hx hs j) = some (c i j) := by
  let p := fun z : ↥S × ↥S => (number hx hs z.1.val,number hx hs z.2.val)
  have hp : Function.Injective p := by
    intro a b h
    exact Prod.ext (Subtype.ext (number_inj hx hs a.1.property b.1.property (congrArg Prod.fst h)))
      (Subtype.ext (number_inj hx hs a.2.property b.2.property (congrArg Prod.snd h)))
  exact hp.extend_apply (fun z => some (c z.1.val z.2.val)) (fun _ => none)
    (⟨i,hi⟩,⟨j,hj⟩)

theorem decode {hy : y ∈ T} {ht : T.card ≤ M} {c' : J → J → C}
    (he : code hx hs c = code hy ht c') :
    ∃ R, Match S T R ∧ R x y ∧ ∀ ⦃a b a' b'⦄, R a a' → R b b' → c a b = c' a' b' := by
  let R := fun i j => i ∈ S ∧ j ∈ T ∧ number hx hs i = number hy ht j
  have he' : S.image (number hx hs) = T.image (number hy ht) :=
    congrArg (fun a => a.2.1) he
  refine ⟨R,?_,⟨hx,hy,congrArg Prod.fst he⟩,?_⟩
  · refine ⟨fun e => e.1,fun e => e.2.1,?_,?_,?_,?_⟩
    · intro i hi
      obtain ⟨j,hj,e⟩ := mem_image.mp (he' ▸ mem_image_of_mem (number hx hs) hi :
        number hx hs i ∈ T.image (number hy ht))
      exact ⟨j,hi,hj,e.symm⟩
    · intro j hj
      obtain ⟨i,hi,e⟩ := mem_image.mp (he'.symm ▸ mem_image_of_mem (number hy ht) hj :
        number hy ht j ∈ S.image (number hx hs))
      exact ⟨i,hi,hj,e⟩
    · intro i j k a b
      exact number_inj hx hs a.1 b.1 (a.2.2.trans b.2.2.symm)
    · intro i j k a b
      exact number_inj hy ht a.2.1 b.2.1 (a.2.2.symm.trans b.2.2)
  · intro i j a b u v
    apply Option.some.inj
    rw [← read hx hs c u.1 v.1,he,u.2.2,v.2.2,read hy ht c' u.2.1 v.2.1]

end Table
end
end Cycles
