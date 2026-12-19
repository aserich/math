module
public import Occupy.Center

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}

def secondZ (A : Batch r s d) := ∑ j ∈ support A, W A j
def firstDiff (A : Batch r s d) := ∑ j ∈ support A, diff A j * W A j

theorem absorb_exp (P : Params r s d) (c : ℝ) (hu : 0 < u) (ht : 0 < t) :
    ∀ᶠ A in large r s d,
      ((support A).card:ℝ) * (c * exp (-(A.m:ℝ)*u)) ≤ t := by
  let q := exp (-u)
  have hq : q < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have hq0 : 0 < q := exp_pos _
  have hx := (tendsto_self_mul_const_pow_of_lt_one hq0.le hq).mul_const (r:ℝ)
  have hy := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq
  have hw := ((hx.add hy).mul_const |c|).comp (many r s d)
  simp only [zero_mul,add_zero] at hw
  filter_upwards [hw.eventually (gt_mem_nhds ht)] with X h
  have he : (support X).card ≤ X.m*r+1 := by
    rw [support,card_range,← X.one]
    exact Nat.add_le_add_right ((min_le_left _ _).trans (Nat.le_mul_of_pos_left _ P.hd)) _
  have he' : ((support X).card:ℝ) ≤ (X.m:ℝ)*r+1 := by exact_mod_cast he
  rw [neg_mul, ← mul_neg,exp_nat_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)) (by positivity)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right he' (by positivity)) ?_
  change _ ≤ t
  change ((X.m:ℝ)*q^X.m*r + q^X.m)*|c| < t at h
  exact le_trans (le_of_eq (by unfold q at *; ring)) h.le

theorem collar_bound (P : Params r s d) (sub : (d:ℝ) < critical r s)
    (hu : 0 < u) (ht : 0 < t) (ht1 : t < 1) :
    ∀ᶠ A in large r s d, firstDiff A ≤ 0 →
      secondZ A ≤ (1+t) * ∑ j ∈ inside A u, W A j + t := by
  let δ := min u (mid r s)
  have hx := mid_pos P.hr P.hs
  have hδ : 0 < δ := lt_min hu hx
  have hz : t*δ < mid r s := (mul_lt_of_lt_one_left hδ ht1).trans_le (min_le_right _ _)
  have hv : t*δ ≤ t*u := mul_le_mul_of_nonneg_left (min_le_left _ _) ht.le
  obtain ⟨B,ε,hB,hε,h⟩ := left_exp P sub (mul_pos ht hδ) hz
  let C := (1+mid r s/u)*B
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [absorb_exp P C hε ht] with X hb hf
  refine (show secondZ X ≤ secondZ X - firstDiff X/u by
    linarith only [div_nonpos_of_nonpos_of_nonneg hf hu.le]).trans ?_
  refine le_trans ?_ (add_le_add_right hb _)
  unfold secondZ firstDiff inside
  rw [Finset.sum_div,← sum_sub_distrib,sum_filter,mul_sum,← nsmul_eq_mul,← sum_const,
    ← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  rw [mul_ite,mul_zero,show W X j - diff X j * W X j / u = (1-diff X j/u) * W X j by ring]
  have hw := W_nonneg X j
  have he : 0 ≤ C*exp (-(X.m:ℝ)*ε) := by positivity
  by_cases h1 : diff X j ≤ -(t*δ)
  · have hg := h X j hj (by unfold diff at h1; linarith)
    have h2 : 1 - diff X j/u ≤ 1 + mid r s/u := by
      rw [sub_eq_add_neg, ← neg_div]
      exact add_le_add_right (div_le_div_of_nonneg_right
        (by unfold diff; linarith [loc_nonneg X j]) hu.le) _
    refine le_trans (mul_le_mul h2 hg hw (by positivity)) ?_
    rw [show (1+mid r s/u)*(B*exp (-(X.m:ℝ)*ε)) = C*exp (-(X.m:ℝ)*ε) by unfold C; ring]
    exact le_add_of_nonneg_left (by split <;> positivity)
  have h2 : 1 - diff X j/u ≤ 1+t := by
    rw [sub_eq_add_neg,← neg_div]
    exact add_le_add_right ((div_le_iff₀ hu).mpr (by linarith)) _
  by_cases h3 : diff X j ≤ u
  · rw [ite_eq_left (abs_le.mpr ⟨by nlinarith,h3⟩)]
    exact (mul_le_mul_of_nonneg_right h2 hw).trans (le_add_of_nonneg_right he)
  rw [ite_eq_right (fun g => h3 (abs_le.mp g).2), zero_add]
  exact (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((one_le_div hu).mpr (le_of_not_ge h3))) hw).trans he
end
end Occupy
