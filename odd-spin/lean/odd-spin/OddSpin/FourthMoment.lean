module
public import OddSpin.ReadFour
public import OddSpin.ObservableProjection

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Four-spin Gaussian response on the upper plateau -/
open Moment OneStep Set
variable {m v : ℝ} {T : Shape}

lemma cell4 (ht : Valid 4 T) (hm : m ≤ 1) (h : m < T 0 1) :
    cell T m (Finset.range 4) 2 =
      (if m ≤ T 0 2 then ({0,1,2}:Team) else {2}) ∪
      (if m ≤ T 2 3 then {3} else ∅) := by
  have hh : m ≤ T 2 1 ↔ m ≤ T 0 2 :=
    ⟨fun e => ht.lift h.le (e.trans_eq (ht.comm 2 1)),
      fun e => ht.lift (e.trans_eq (ht.comm 0 2)) h.le⟩
  rw [show Finset.range 4 = ({0,1,2,3}:Team) by decide,cell]
  simp only [Finset.filter_insert,Finset.filter_singleton,ht.comm 2 0,hh,ht.refl (by decide : 2<4)]
  split_ifs <;> decide

lemma fourth_moment (ht : Valid 4 T) (hm : m ≤ 1) (h : m < T 0 1)
    (ht₀ : T 0 2 ≠ m) (ht₂ : T 2 3 ≠ m) :
    treeProduct m (normalPower m v) 4 T =
    Replica.ref4 m (gaussianMoment m v 1) (gaussianMoment m v 2) (fourthView T) := by
  have hc := cell4 ht hm h
  let S : Team := Finset.range 4
  change (∏ A ∈ parts T m S, normalPower m v A.card) =
    if m < T 2 3 then (if m < T 0 2 then _ else _) else 0
  rcases lt_or_gt_of_ne ht₂ with h₂ | h₂
  · rw [ite_eq_right h₂.not_gt]
    apply Finset.prod_eq_zero (Finset.mem_image_of_mem (cell T m S) (show 2 ∈ S by decide))
    unfold S
    rw [hc,ite_eq_right h₂.not_ge,Finset.union_empty]
    apply normalPower_odd
    split
    · exact ⟨1,by decide⟩
    · exact odd_one
  rw [ite_eq_left h₂]
  rw [ite_eq_left h₂.le] at hc
  rcases lt_or_gt_of_ne ht₀ with h₀|h₀
  · rw [ite_eq_right h₀.not_gt]
    rw [ite_eq_right h₀.not_ge] at hc
    have hx : cell T m S 0 = {0,1} := by
      have h₃ : T 0 3 < m := lt_of_not_ge fun hh =>
        h₀.not_ge (ht.lift hh (h₂.le.trans_eq (ht.comm _ _)))
      ext i
      rw [mem_cell,←show Finset.range 4 = S from rfl,Finset.mem_range]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨hi,hi'⟩
        interval_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | exact (h₀.not_ge hi').elim | exact (h₃.not_ge hi').elim
      rintro (rfl|rfl)
      · exact ⟨by decide,hm.trans_eq (ht.refl (by decide)).symm⟩
      exact ⟨by decide,h.le⟩
    have hz : cell T m S 2 = {2,3} := hc.trans (by decide)
    have he : parts T m S = {{0,1},{2,3}} := by
      change (Finset.range 4).image (cell T m S) = _
      rw [show Finset.range 4 = ({0,1,2,3}:Team) by decide]
      simp only [Finset.image_insert,Finset.image_singleton,←same_cell ht S h.le,
        ←same_cell ht S h₂.le,hx,hz]
      decide
    rw [he,Finset.prod_insert (by decide),Finset.prod_singleton,_root_.pow_two]
    rfl
  rw [ite_eq_left h₀]
  have hh : ∀ i ∈ S, m ≤ T 2 i := by
    rw [ite_eq_left h₀.le] at hc
    intro i hi
    apply (mem_cell.mp (show i ∈ cell T m S 2 from ?_)).2
    exact (show cell T m S 2 = S from hc.trans (by decide)).symm ▸ hi
  rw [parts_single (fun i hi j hj => ht.lift ((hh i hi).trans_eq (ht.comm 2 i)) (hh j hj))
    (by decide : S.Nonempty),Finset.prod_singleton]
  rfl


end
end OddSpin.Layer
