module
public import RowLP.Realization

@[expose] public section
namespace RowLP.Separation
open MultiView.Many Finset
noncomputable section

theorem max_six (a : RowChoice) : tally a ≤ 6 := by
  have he : four (a 0) (a 1) (a 2) (a 3) = a := by funext i; fin_cases i <;> rfl
  rw [← he]
  exact (by decide : ∀ a b c d, tally (four a b c d) ≤ 6) _ _ _ _

set_option maxHeartbeats 1500000 in
theorem inj : Function.Injective starAt :=
  fun i j => (by decide : ∀ i j, starAt i = starAt j → i = j) i j

set_option maxHeartbeats 3000000 in
theorem support (e : RowChoice) (ht : tally e = 6) : ∃ k, starAt k = e := by
  have he : four (e 0) (e 1) (e 2) (e 3) = e := by funext i; fin_cases i <;> rfl
  rw [← he] at *
  exact (by decide : ∀ a b c d, tally (four a b c d) = 6 → ∃ k, starAt k = four a b c d) _ _ _ _ ht

theorem full_column {z : RowChoice → ℝ} (hz : Rows z)
    (hv : value (weight W) z = 18) (e : RowChoice) (hp : z e ≠ 0) : ∃ k, starAt k = e := by
  have ht := Separation.total hz 0
  norm_num [I] at ht
  have hn (a : RowChoice) (_ : a ∈ (univ : Finset _)) : 0 ≤ z a * (6 - weight W a) := by
    refine mul_nonneg (hz.nonneg a) (sub_nonneg.mpr ?_)
    rw [pair_sum]
    exact_mod_cast max_six a
  have he := single_le_sum hn (mem_univ e)
  rw [show (∑ a, z a * (6 - weight W a)) = 0 by
    unfold value at hv
    simp only [mul_sub,sum_sub_distrib,← sum_mul,ht,hv]
    norm_num] at he
  have h := (mul_eq_zero.mp (le_antisymm he (hn e (mem_univ _)))).resolve_left hp
  apply support
  rw [pair_sum] at h
  exact_mod_cast (sub_eq_zero.mp h).symm

set_option maxHeartbeats 1500000 in
theorem system (x : Fin 6 → ℝ)
    (h : ∀ (v : V) (i : I), (∑ k, if starAt k v = i then x k else 0) = 1) (k : Fin 6) :
    x k = 1/2 := by
  have h00 := h 0 0
  have h01 := h 0 1
  have h02 := h 0 2
  have h10 := h 1 0
  have h11 := h 1 1
  have h12 := h 1 2
  have h20 := h 2 0
  have h21 := h 2 1
  have h22 := h 2 2
  have h30 := h 3 0
  have h31 := h 3 1
  have h32 := h 3 2
  norm_num [Fin.sum_univ_succ,starAt,four] at h00 h01 h02 h10 h11 h12 h20 h21 h22 h30 h31 h32
  fin_cases k <;> norm_num <;>
    linarith only [h00,h01,h02,h10,h11,h12,h20,h21,h22,h30,h31,h32]

theorem unique_coordinates {z : RowChoice → ℝ} (hz : Rows z)
    (hv : value (weight W) z = 18) (k : Fin 6) :
    z (starAt k) = 1/2 := by
  refine system (fun i => z (starAt i)) ?_ k
  intro v i
  calc
    _ = ∑ e ∈ univ.image starAt, if e v = i then z e else 0 := by
      rw [sum_image inj.injOn]
    _ = ∑ e, if e v = i then z e else 0 := by
      apply sum_subset (subset_univ _)
      intro e _ he
      have h : z e = 0 := by
        by_contra hp
        obtain ⟨j,rfl⟩ := full_column hz hv e hp
        exact he (mem_image_of_mem starAt (mem_univ j))
      simp [h]
    _ = 1 := hz.rows v i

theorem unique {z : RowChoice → ℝ} (hz : Rows z)
    (hv : value (linear (RowLP.Common.blocks (Fin 6) (1/4)) data) z = 18) :
    z = fractional := by
  rw [realization] at hv
  funext e
  by_cases h : ∃ k, starAt k = e
  · obtain ⟨k,rfl⟩ := h
    exact (unique_coordinates hz hv k).trans (unique_coordinates rows attains k).symm
  rw [of_not_not ((mt (full_column hz hv e)) h),
    of_not_not ((mt (full_column rows attains e)) h)]
