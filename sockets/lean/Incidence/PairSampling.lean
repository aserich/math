module
public import Incidence.PairEvents

@[expose] public section
open Selection Finset Filter Topology Real Sockets
open scoped Classical
noncomputable section
namespace Codes.Simple.ParallelPairs

variable {Y : Type} {n k d m j : ℕ} {tag : Fin k → Y}
  {v : Fin k → Fin d} {w : Fin k → Fin m}


variable [DecidableEq Y]

def candidates (tag : Fin k → Y) (F : Finset (Fin n)) (i j : Fin k) :=
  ((F ×ˢ lane tag i) ×ˢ (F ×ˢ lane tag j)).filter fun z => z.1 ≠ z.2
def mass (tag : Fin k → Y) (i j : Fin k) := (lane tag i).card * (lane tag j).card
theorem mass_pos (tag : Fin k → Y) (i j : Fin k) : 0 < mass tag i j :=
  Nat.mul_pos (card_pos.mpr (lane_nonempty _ _)) (card_pos.mpr (lane_nonempty _ _))

theorem sample_bounds (tag : Fin k → Y) (F : Finset (Fin n)) (i j : Fin k) :
    (F.card - 1)^2 * mass tag i j ≤ (candidates tag F i j).card ∧
    (candidates tag F i j).card ≤ n^2 * mass tag i j := by
  let G := F ×ˢ lane tag i
  let H := F ×ˢ lane tag j
  have he : (candidates tag F i j).card = ∑ x ∈ G, (H.erase x).card := by
    change ((G ×ˢ H).filter _).card = _
    rw [card_eq_sum_ones, sum_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    exact congrArg Finset.card (by ext y; simp [ne_comm,and_comm])
  constructor
  · rw [he]
    calc
      _ ≤ G.card * ((F.card - 1) * (lane tag j).card) := by
        unfold G mass
        rw [card_product]
        calc
          _ = ((F.card - 1) * (lane tag i).card) * ((F.card - 1) * (lane tag j).card) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      _ = ∑ _x ∈ G, (F.card - 1) * (lane tag j).card := by simp
      _ ≤ _ := by
        apply sum_le_sum; intro x _
        have hh : H.card - 1 ≤ (H.erase x).card := by
          by_cases hx : x ∈ H
          · rw [card_erase_of_mem hx]
          · rw [erase_eq_of_notMem hx];omega
        apply le_trans _ hh
        rw [show H.card = _ from card_product F (lane tag j),Nat.sub_mul,one_mul]
        have := card_pos.mpr (lane_nonempty tag j)
        omega
  apply le_trans (card_filter_le _ _)
  rw [card_product,card_product,card_product]
  have hf : F.card ≤ n := by simpa using F.card_le_univ
  unfold mass
  calc
    _ = F.card^2 * ((lane tag i).card * (lane tag j).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hf _)

def unused (A : Finset (Occ n w)) := univ \ seen A
theorem unused_size (A : Finset (Occ n w)) : n - A.card ≤ (unused A).card := by
  rw [unused,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  exact Nat.sub_le_sub_left card_image_le _

theorem unused_off {A : Finset (Occ n w)} {p} (hp : p ∈ A) :
    (first p).1 ∉ unused A ∧ (second p).1 ∉ unused A := by
  have he : p.1 ∉ unused A := fun h => (mem_sdiff.mp h).2 (mem_image_of_mem Prod.fst hp)
  exact ⟨he,he⟩

theorem hit_constant (v : Fin k → Fin d) {A : Finset (Occ n w)} {p : Occ n w}
    (hp : p.1 ∈ unused A) {z : Wire n k × Wire n k}
    (hz : z ∈ candidates tag (unused A) p.2.val.1 p.2.val.2) :
    averageHit tag v A z.1 z.2 = weight tag v (insert p A) := by
  obtain ⟨hz,hne⟩ := mem_filter.mp hz
  obtain ⟨hu,hv⟩ := mem_product.mp hz
  obtain ⟨hi,ht⟩ := mem_product.mp hu
  obtain ⟨hj,hs⟩ := mem_product.mp hv
  let f (i : Bool) := if i then first p else second p
  let g (i : Bool) := if i then z.1 else z.2
  have hf : Function.Injective f := by
    intro i j h
    cases i <;> cases j <;> simp_all only [f,Bool.false_eq_true,↓reduceIte,
      distinct p,(distinct p).symm]
  have hg : Function.Injective g := by
    intro i j h
    cases i <;> cases j <;> simp_all only [g,Bool.false_eq_true,↓reduceIte,
      hne.symm]
  obtain ⟨e,he,hb,_⟩ := placement (t:=kind n tag) (P:=fun u => u.1 ∈ unused A)
    hf hg (fun i => by cases i;exact (lane_mem.mp hs).symm;exact (lane_mem.mp ht).symm)
    (fun i => by cases i <;> exact hp) (fun i => by cases i; exact hj;exact hi)
  have he1 : e.val (first p) = z.1 := he true
  have he2 : e.val (second p) = z.2 := he false
  rw [← hit_eq,← he1,← he2]
  exact hit_invariant tag v A e (fun r hr =>
    ⟨hb _ (unused_off hr).1,hb _ (unused_off hr).2⟩)
end Codes.Simple.ParallelPairs
