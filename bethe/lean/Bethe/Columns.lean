module
public import Bethe.Sort

@[expose] public section
namespace Bethe.Cube
noncomputable section
open Real Finset
open scoped Classical

variable {I A : Type} [Fintype I] [Fintype A] {m n : ℕ}

def LSM {J : Type} [Lattice J] (F : J → ℝ) :=
  ∀ x y, F x * F y ≤ F (x ⊓ y) * F (x ⊔ y)

def count (u : I → Bool) := (univ.filter (fun i => u i = true)).card
def down (u : Fin m → Bool) (i : Fin m) : Bool := decide (i.val < count u)
def layer (X : I → Fin m → Bool) (i : Fin m) (a : I) := down (X a) i
def columns (Y : Fin m → I → Bool) (a : I) (i : Fin m) := Y i a
def sortRows (Y : Fin m → I → Bool) : Fin m → I → Bool := layer (columns Y)

theorem count_eq (u : I → Bool) : count u = ∑ i, if u i then 1 else 0 := by
  simp [count,sum_boole]

theorem count_le (u : Fin m → Bool) : count u ≤ m :=
  (card_filter_le _ _).trans_eq (by simp)

theorem sorted {u : Fin m → Bool} (h : Antitone u) : down u = u := by
  funext i
  cases hi : u i with
  | true =>
    have he : Iic i ⊆ univ.filter (fun j => u j = true) := by
      intro j hj
      have hh := h (mem_Iic.mp hj)
      rw [hi] at hh
      exact mem_filter.mpr ⟨mem_univ _,by
        cases ht : u j
        · rw [ht] at hh
          exact ((by decide : ¬ true ≤ false) hh).elim
        rfl⟩
    have hc := card_le_card he
    rw [Fin.card_Iic] at hc
    exact decide_eq_true hc
  | false =>
    have he : univ.filter (fun j => u j = true) ⊆ Iio i := by
      intro j hj
      apply mem_Iio.mpr
      by_contra! hji
      have hh := h hji
      rw [hi,(mem_filter.mp hj).2] at hh
      exact (by decide : ¬ true ≤ false) hh
    have hc := card_le_card he
    rw [Fin.card_Iio] at hc
    exact decide_eq_false (not_lt.mpr hc)

theorem sorted_count (u : Fin m → Bool) : count (down u) = count u := by
  rcases (count_le u).eq_or_lt with h|h
  · have he : down u = fun _ => true := funext fun i => decide_eq_true (h.symm ▸ i.isLt)
    rw [he,h];simp [count]
  let i : Fin m := ⟨count u,h⟩
  have he : univ.filter (fun j => down u j = true) = Iio i := by
    ext j
    simp only [mem_filter,mem_univ,true_and,down,decide_eq_true_eq,mem_Iio]
    rfl
  change (univ.filter (fun j => down u j = true)).card = _
  rw [he,Fin.card_Iio]

theorem column_perm (u : Fin m → Bool) (σ : Equiv.Perm (Fin m)) :
    count (u ∘ σ) = count u := by
  rw [count_eq,count_eq]
  exact Equiv.sum_comp σ (fun i => if u i then 1 else 0)

theorem rearranged (u : Fin m → Bool) :
    ∃ σ : Equiv.Perm (Fin m), down u = u ∘ σ := by
  let σ := Tuple.sort (fun i => OrderDual.toDual (u i))
  have he : Antitone (u ∘ σ) := fun _ _ h => Tuple.monotone_sort
    (fun i => OrderDual.toDual (u i)) h
  refine ⟨σ,?_⟩
  rw [← sorted he]
  exact funext fun i => by simp [down,column_perm]

theorem column_prod (f : Bool → ℝ) {u v : Fin m → Bool} (h : count u = count v) :
    (∏ i, f (u i)) = ∏ i, f (v i) := by
  obtain ⟨σ,hs⟩ := rearranged u
  obtain ⟨τ,ht⟩ := rearranged v
  have hh : down u = down v := funext fun i => by simp [down,h]
  rw [← Equiv.prod_comp σ (fun i => f (u i)),← Equiv.prod_comp τ (fun i => f (v i))]
  exact prod_congr rfl fun i _ => congrArg f (congrFun (hs.symm.trans (hh.trans ht)) i)

end
end Bethe.Cube
