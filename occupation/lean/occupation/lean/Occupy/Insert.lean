module
public import Occupy.CorrectionProduct
public import Occupy.Average

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {I J C : Type} {T U : Finset (I × J)} {e : I ≃ J} {f : I → C} {g : J → C}
variable [DecidableEq I] [DecidableEq J] [DecidableEq C]
variable [Fintype I] [Fintype J] [Fintype C]

omit [Fintype C] [Fintype J] in
theorem base_union (h : Disjoint T U) (f : I → C) :
    baseProb f (T ∪ U) = baseProb f T * baseProb f U := prod_union h

theorem Valid.insert_average (h : Valid (T ∪ U) f g) (hd : Disjoint T U)
    (h0 : ∀ c, pop f c = pop g c) (hp : ∀ c, 0 < pop f c) (F : (I ≃ J) → ℝ) :
    inflation f T * av (extW f g T) (fun e => if ∀ p ∈ U, e p.1 = p.2 then F e else 0) =
      baseProb f U * (inflation f (T ∪ U) * av (extW f g (T ∪ U)) F) := by
  have ht := h.mono (subset_union_left (s₂:=U))
  have he : (0:ℝ) < (extW f g T).card := by exact_mod_cast card_pos.mpr (ht.nonempty h0)
  rw [av,← sum_filter,← extW_union,← av_times (h.nonempty h0),h.mass h0 hp,base_union hd,
      ← mul_div_assoc,div_eq_iff he.ne',ht.mass h0 hp]
  ring

theorem delete_count {p : I × J} (hp : p ∉ T) (h : Valid (insert p T) f g)
    (h0 : ∀ c, pop f c = pop g c) :
    (extW f g T).card = (pop f (f p.1) - useCount T f (f p.1)) *
        (extW f g (insert p T)).card := by
  have ht := h.mono (subset_insert p T)
  let c := f p.1
  have hc : useCount (insert p T) f c = useCount T f c + 1 := by
    rw [useCount,filter_insert,ite_eq_left (show f p.1 = c from rfl),
      card_insert_of_notMem (fun g => hp (mem_filter.mp g).1)]
    rfl
  have hs := h.le c
  rw [hc] at hs
  rw [ht.extend_card h0,h.extend_card h0,← mul_prod_erase _ _ (mem_univ c),
      ← mul_prod_erase _ (fun j => (pop f j - useCount (insert p T) f j).factorial) (mem_univ c)]
  have he : pop f c - useCount T f c = pop f c - useCount (insert p T) f c + 1 := by omega
  rw [he,Nat.factorial_succ,← mul_assoc,← he]
  congr 1
  apply prod_congr rfl
  intro j hj
  have hj' : f p.1 ≠ j := (mem_erase.mp hj).1.symm
  simp only [useCount,filter_insert,ite_eq_right hj']

theorem hole_count {p : I × J} {m : ℕ} (ht : p ∉ T) (hu : p ∈ U)
    (hm : 2*(T.card+U.card) ≤ m) (h0 : ∀ c, pop f c = pop g c) (hp : ∀ c, m ≤ pop f c) :
    m * (extW f g (T ∪ U)).card ≤ 2 * (extW f g (T ∪ U.erase p)).card := by
  let S := T ∪ U.erase p
  have he : T ∪ U = insert p S := by unfold S; rw [← union_insert,insert_erase hu]
  rw [he]
  by_cases hh : (extW f g (insert p S)).Nonempty
  · have hs : p ∉ S := by simp [S,ht]
    have hv := extW_valid hh.choose_spec
    have hc := delete_count hs hv h0
    change _ ≤ 2*(extW f g S).card
    rw [hc,← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    have h1 := useCount_le S f (f p.1)
    have h2 : S.card ≤ T.card + U.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_le_card (erase_subset _ _)) _)
    have h3 := hp (f p.1)
    omega
  rw [not_nonempty_iff_eq_empty.mp hh,card_empty,mul_zero]
  exact Nat.zero_le _
end
end Occupy
