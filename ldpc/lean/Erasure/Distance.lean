module
public import Erasure.Summation

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {n u : ℕ} {σ : Matching n 6} {x : Words n 2} {s : Mask n 2}
    {V : Finset (Fin n × Fin 2)} {T : Finset (Fin n)}
open scoped Classical

theorem supported (hx : x ∈ hidden bits36 checks σ s) :
    ((support x).card:ℝ) ≤ freeCount bits36 checks σ s := by
  let f := fun j => if freeBit bits36 checks σ s j then (1:ℝ) else 0
  have he (j) (hj : j ∈ support x) : f j = 1 :=
    ite_eq_left (show freeBit bits36 checks σ s j from ⟨x,hx,(mem_filter.mp hj).2⟩)
  have ht := sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ (support x))
    (fun _ _ _ => by unfold f;split <;> norm_num)
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one] at ht
  exact ht

theorem fail_small (hn : 0 < n) (σ : Matching n 6) (s : Mask n 2) :
    fail bits36 checks σ s ≤ mark (smallCode n σ) + freeCount bits36 checks σ s / (radius*n) := by
  have hh := supported (zero_mem bits36 checks σ s)
  have ht : 0 ≤ freeCount bits36 checks σ s := (Nat.cast_nonneg _).trans hh
  have hr := radius_pos
  by_cases ha : smallCode n σ
  · rw [mark,ite_eq_left ha]
    exact (fail_bounded _ _ _ _).2.trans (le_add_of_nonneg_right (by positivity))
  rw [mark,ite_eq_right ha,zero_add]
  by_cases hu : ∃ x ∈ hidden bits36 checks σ s, 0 < (support x).card
  · obtain ⟨x,hx,hp⟩ := hu
    have hc : radius*n < ((support x).card:ℝ) :=
      lt_of_not_ge fun h => ha ⟨x,(mem_hidden.mp hx).1,hp,h⟩
    exact (fail_bounded _ _ _ _).2.trans ((one_le_div (by positivity)).mpr
      (hc.le.trans (supported hx)))
  have he : hidden bits36 checks σ s = {clear n 2} := by
    ext x
    rw [mem_singleton]
    constructor
    · intro hx
      funext i j
      refine Bool.eq_false_iff.mpr fun hij => hu ⟨x,hx,card_pos.mpr ?_⟩
      exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩⟩
    rintro rfl;exact zero_mem _ _ _ _
  rw [fail,he,card_singleton,Nat.cast_one,inv_one,sub_self]
  positivity

theorem block_price {ε : ℝ} (hn : 0 < n) (h : ε ∈ Probability) :
    blockError bits36 checks h n ≤ chance (smallCode n) + 4/radius*bitError bits36 checks h n := by
  let p := Selection.Dist.uniform (Matching n 6)
  have ht := p.mono fun σ => (eraseMask h n 2).mono (fail_small hn σ)
  simp only [Selection.Dist.add,Selection.Dist.const,Selection.Dist.div] at ht
  refine ht.trans_eq ?_
  unfold bitError chance mean
  have := radius_pos
  push_cast
  unfold p
  field_simp
  ring

theorem bits_below {ε : ℝ} (h : ε ∈ Probability) (he : ε < threshold) :
    Tendsto (bitError bits36 checks h) atTop (𝓝 0) := by
  rw [funext (bayes bits36 checks h)]
  simpa only [mul_zero,zero_div] using! ((extrinsic_zero h he).const_mul ε).div_const 2

theorem block_below {ε : ℝ} (h : ε ∈ Probability) (he : ε < threshold) :
    Tendsto (blockError bits36 checks h) atTop (𝓝 0) := by
  have ht := distance.add ((bits_below h he).const_mul (4/radius))
  rw [mul_zero,add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => (block_bounded _ _ _ _).1) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact block_price hn h


end
end OnePool.Erasure
