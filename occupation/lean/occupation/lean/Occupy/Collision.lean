module
public import Occupy.Reuse

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {n d m k l h L M j : ℕ}
variable {T U V : Pattern n d m k} {a b : Edge n d m k}
variable {X : Rep n d m k l} {D : Rep n d m k h}
variable {C : Type} [Fintype C] [DecidableEq C] {w : C → ℕ}
variable {e : Ports n d ≃ Ports m k}
variable (p : Paint n d m k w)

open scoped Classical
variable [NeZero l]

def Rep.swap (X : Rep n d m k l) : Rep m k n d l := fun i => (X i).swap

omit [NeZero l] in
theorem Rep.swap_inj : Function.Injective (Rep.swap (n:=n) (d:=d) (m:=m) (k:=k) (l:=l)) :=
  fun _ _ h => congrArg (fun X => Rep.swap X) h

omit [NeZero l] in
theorem Rep.of_not_conflict {S : Finset (Fin n)} (h : ¬X.conflict S) :
    Function.Injective X.v ∧ ∀ i, X.v i ∉ S := by
  constructor
  · intro i j he
    by_contra hn
    exact h ⟨j,Or.inr ⟨i,hn,he⟩⟩
  · intro i hi
    exact h ⟨i,Or.inl hi⟩

omit [NeZero l] in
theorem Rep.notFresh (T : Pattern n d m k) (h : ¬Fresh T X) :
    X.conflict (variablesOf T) ∨ X.swap.conflict (factorsOf T) := by
  by_contra! hh
  have a := of_not_conflict hh.1
  have b := of_not_conflict hh.2
  exact h ⟨a.1,b.1,a.2,b.2⟩

theorem rep_card (n d m k l : ℕ) [NeZero l] :
    Fintype.card (Rep n d m k l) = (n*(d*d)*(m*(k*k)))^l := by
  simp [Rep,Side,ZMod.card]

theorem rep_upper (n d m k l : ℕ) [NeZero l] (h : n ≤ m*k) :
    Fintype.card (Rep n d m k l) ≤ (k*(d*d)*(k*k))^l * m^(2*l) := by
  rw [rep_card,pow_mul,← mul_pow]
  apply Nat.pow_le_pow_left
  calc
    _ ≤ m*k*(d*d)*(m*(k*k)) := by gcongr
    _ = _ := by ring

def collisionCost (d k M l : ℕ) := (d+1)*l*(k*(d*d)*(k*k))^l*(M+l)

theorem collision_bound (T : Pattern n d m k) (hT : T.card ≤ M) (l : ℕ) [NeZero l]
    (hd : m ≤ d*n) (hk : n ≤ m*k) :
    ((univ.filter fun X : Rep n d m k l => ¬Fresh T X).card * m) ≤
      collisionCost d k M l * m^(2*l) := by
  let V := univ.filter (fun X : Rep n d m k l => X.conflict (variablesOf T))
  let U := univ.filter (fun X : Rep n d m k l => X.swap.conflict (factorsOf T))
  let F := univ.filter (fun X : Rep m k n d l => X.conflict (factorsOf T))
  have hg : (univ.filter fun X : Rep n d m k l => ¬Fresh T X) ⊆ V ∪ U := by
    intro X hX
    rw [mem_union]
    exact (X.notFresh T (mem_filter.mp hX).2).imp
      (fun h => mem_filter.mpr ⟨mem_univ _,h⟩) (fun h => mem_filter.mpr ⟨mem_univ _,h⟩)
  have he : U.card ≤ F.card :=
    card_le_card_of_injOn Rep.swap (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
      Rep.swap_inj.injOn
  have hh : Fintype.card (Rep m k n d l) = Fintype.card (Rep n d m k l) := by
    rw [rep_card,rep_card,Nat.mul_comm (m*(k*k))]
  have hf : (factorsOf T).card ≤ M := card_image_le.trans hT
  have hv : (variablesOf T).card ≤ M := card_image_le.trans hT
  have ha := Rep.conflicts (d:=d) (m:=m) (k:=k) (l:=l) (variablesOf T)
  have hb := Rep.conflicts (d:=k) (m:=n) (k:=d) (l:=l) (factorsOf T)
  rw [hh] at hb
  have hm := rep_upper n d m k l hk
  let B := l * ((k*(d*d)*(k*k))^l * m^(2*l) * (M+l))
  have ha' : V.card*n ≤ B := ha.trans (by unfold B; gcongr)
  have hb' : U.card*m ≤ B := (Nat.mul_le_mul_right _ he).trans (hb.trans (by unfold B; gcongr))
  refine (Nat.mul_le_mul_right m ((card_le_card hg).trans (card_union_le V U))).trans ?_
  rw [Nat.add_mul]
  have hw : V.card*m ≤ d*B := by
    refine (Nat.mul_le_mul_left _ hd).trans ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ ha'
  exact (Nat.add_le_add hw hb').trans_eq (by unfold B collisionCost; ring)
end
end Occupy
