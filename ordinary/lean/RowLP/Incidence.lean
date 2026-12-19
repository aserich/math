module

public import RowLP.Rows

@[expose] public section

/-! An item uses a row at its endpoint but misses a second row there.
The two row sums therefore pay for up to twice its multiplicity. -/

namespace RowLP
open Transfer
open Finset hiding diag
open MultiView.Many
noncomputable section
variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]

def crossItems (e : Tuple V I) : Finset (Item V I) :=
  (univ.filter (fun p : Edge V => e p.val.1 ≠ e p.val.2)).image (entry e)

omit [Fintype I] in
theorem item_spec {e : Tuple V I} {u : Item V I} (h : u ∈ crossItems e) :
    e u.1.val.1 = u.2.1 ∧ e u.1.val.2 = u.2.2 ∧ u.2.1 ≠ u.2.2 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  exact ⟨rfl,rfl,(mem_filter.mp hp).2⟩

omit [Fintype I] in
theorem item_inside (e : Tuple V I) (u : Item V I) (h : u ∈ crossItems e) :
    ends u ⊆ objects e := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  rw [ends, insert_subset_iff,singleton_subset_iff]
  exact ⟨occurs e _,occurs e _⟩

omit [Fintype I] [Fintype V] in
theorem two_ends (p : Item V I) : (ends p).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

variable (a : V) {z : Tuple V I → ℝ}

def demand (hz : Rows z) : Demands (Tuple V I) (ends (V := V) (I := I)) (Fintype.card V) where
  vertices := objects
  items := crossItems
  z := moved a z
  nonneg := hz.moved_nn a
  active := fun e he => several a e (active a e he)
  width := width
  contained := item_inside

theorem endpoint (hz : Rows z) (p : Item V I) (i : I) (v b : V)
    (hf : ∀ e, p ∈ crossItems e → e v = i ∧ e b ≠ i) :
    (demand a hz).X p ≤ (demand a hz).Y i := by
  have he (e : Tuple V I) :
      (if p ∈ crossItems e then moved a z e * factor (objects e).card else 0) ≤
      (if i ∈ objects e then moved a z e else 0) +
        (if e v = i then moved a z e else 0) - (if e b = i then moved a z e else 0) := by
    have hn := hz.moved_nn a e
    by_cases hp : p ∈ crossItems e
    · obtain ⟨hv,hb⟩ := hf e hp
      have hi := (mem_objects e i).mpr ⟨v,hv⟩
      rw [ite_eq_left hp,ite_eq_left hi,ite_eq_left hv,ite_eq_right hb]
      by_cases h0 : moved a z e = 0
      · simp [h0]
      have hk := (factor_properties (several a e (active a e h0))).2.1
      linarith only [mul_le_mul_of_nonneg_left hk hn]
    rw [ite_eq_right hp]
    by_cases hb : e b = i
    · rw [ite_eq_left hb,ite_eq_left ((mem_objects e i).mpr ⟨b,hb⟩)]
      split <;> linarith
    rw [ite_eq_right hb,sub_zero]
    exact add_nonneg (by split <;> simp [hn]) (by split <;> simp [hn])
  have hs := sum_le_sum (s := univ) fun e _ => he e
  rw [sum_sub_distrib,sum_add_distrib,hz.row_identity a v,hz.row_identity a b,
    add_sub_cancel_right] at hs
  exact hs

/-- The full LP needs no local distribution on partitions. -/
theorem balanced (hz : Rows z) : (demand a hz).Balanced := by
  intro p i hi
  rcases mem_insert.mp hi with h|h
  · subst i
    exact endpoint a hz p _ p.1.val.1 p.1.val.2 fun e he =>
      ⟨(item_spec he).1, (item_spec he).2.1.trans_ne (item_spec he).2.2.symm⟩
  · have hi' : i = p.2.2 := mem_singleton.mp h
    subst i
    exact endpoint a hz p _ p.1.val.2 p.1.val.1 fun e he =>
      ⟨(item_spec he).2.1, (item_spec he).1.trans_ne (item_spec he).2.2⟩

omit [Fintype I] in
theorem cross_sum (e : Tuple V I) (w : Item V I → ℝ) :
    ∑ u ∈ crossItems e, w u =
      ∑ p : Edge V, if e p.val.1 ≠ e p.val.2 then w (entry e p) else 0 := by
  rw [crossItems,sum_image (fun _ _ _ _ h => congrArg Prod.fst h),sum_filter]

end
end RowLP
