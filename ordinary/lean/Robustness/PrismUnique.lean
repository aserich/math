module
public import Robustness.PrismData

@[expose] public section
namespace RowLP.Prism
open MultiView.Many Finset
noncomputable section

/-- The six stars and the two triangles. -/
def col (k : Fin 8) : Column := match k with
  | 0 => three 2 0 0
  | 1 => three 0 2 0
  | 2 => three 0 0 2
  | 3 => three 2 1 1
  | 4 => three 1 2 1
  | 5 => three 1 1 2
  | 6 => three 0 0 0
  | 7 => three 1 1 1

theorem col_inj : Function.Injective col :=
  fun i j => (by decide : ∀ i j, col i = col j → i = j) i j

theorem support (e : Column) (ht : tally e = 3) : ∃ k, col k = e := by
  have he : three (e 0) (e 1) (e 2) = e := by funext i; fin_cases i <;> rfl
  rw [← he] at *
  exact (by decide : ∀ a b c, tally (three a b c) = 3 → ∃ k, col k = three a b c) _ _ _ ht

theorem full_column {z : Column → ℝ} (hz : Rows z)
    (hv : value (weight W) z = 9) (e : Column) (hp : z e ≠ 0) : ∃ k, col k = e := by
  have ht := Separation.total hz 0
  norm_num [I] at ht
  have hn (a : Column) (_ : a ∈ (univ : Finset _)) : 0 ≤ z a * (3 - weight W a) := by
    refine mul_nonneg (hz.nonneg a) (sub_nonneg.mpr ?_)
    rw [pair_sum]
    exact_mod_cast max_three a
  have he := single_le_sum hn (mem_univ e)
  rw [show (∑ a, z a * (3 - weight W a)) = 0 by
    unfold value at hv
    simp only [mul_sub,sum_sub_distrib,← sum_mul,ht,hv]
    norm_num] at he
  have h := (mul_eq_zero.mp (le_antisymm he (hn e (mem_univ _)))).resolve_left hp
  apply support
  rw [pair_sum] at h
  exact_mod_cast (sub_eq_zero.mp h).symm

set_option maxHeartbeats 1500000 in
theorem system (x : Fin 8 → ℝ) (hn : ∀ k, 0 ≤ x k)
    (h : ∀ (v : V) (i : I), (∑ k, if col k v = i then x k else 0) = 1) (k : Fin 8) :
    x k = if k.val < 6 then 1/2 else 0 := by
  have h00 := h 0 0
  have h01 := h 0 1
  have h02 := h 0 2
  have h10 := h 1 0
  have h11 := h 1 1
  have h12 := h 1 2
  have h20 := h 2 0
  have h21 := h 2 1
  have h22 := h 2 2
  norm_num [Fin.sum_univ_succ,col,three] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  fin_cases k <;> norm_num <;>
    linarith only [h00,h01,h02,h10,h11,h12,h20,h21,h22,hn 6,hn 7]

theorem unique_coordinates {z : Column → ℝ} (hz : Rows z)
    (hv : value (weight W) z = 9) (k : Fin 8) :
    z (col k) = if k.val < 6 then 1/2 else 0 := by
  refine system (fun i => z (col i)) (fun _ => hz.nonneg _) ?_ k
  intro v i
  calc
    _ = ∑ e ∈ univ.image col, if e v = i then z e else 0 := by
      rw [sum_image col_inj.injOn]
    _ = ∑ e, if e v = i then z e else 0 := by
      apply sum_subset (subset_univ _)
      intro e _ he
      have h : z e = 0 := by
        by_contra hp
        obtain ⟨j,rfl⟩ := full_column hz hv e hp
        exact he (mem_image_of_mem col (mem_univ j))
      simp [h]
    _ = 1 := hz.rows v i

theorem unique {z : Column → ℝ} (hz : Rows z)
    (hv : value (linear (RowLP.Common.blocks (Fin 6) (1/4)) data) z = 9) :
    z = fractional := by
  rw [realization] at hv
  funext e
  by_cases h : ∃ k, col k = e
  · obtain ⟨k,rfl⟩ := h
    exact (unique_coordinates hz hv k).trans (unique_coordinates rows attains k).symm
  rw [of_not_not ((mt (full_column hz hv e)) h),
    of_not_not ((mt (full_column rows attains e)) h)]

theorem fractional_entry : fractional (three 2 0 0) = 1/2 := by
  simpa only [show col 0 = three 2 0 0 from rfl, ite_eq_left (show (0:Fin 8).val < 6 by decide)]
    using unique_coordinates rows attains 0

end
end RowLP.Prism
