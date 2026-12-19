module
public import Planting.Second

@[expose] public section
namespace Occupy.Planting
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d h L : ℕ} {A : Batch r s d}

/-- The signed first moment is nonpositive. This turns the one-sided
exponential bound on the overlap into an *absolute* deviation estimate. -/
def offset (X : Batch r s d) := ∑ j ∈ support X, W X j * |diff X j|

theorem offset_control (P : Params r s d) (sub : (d:ℝ) < critical r s)
    {t ε : ℝ} (ht : 0 < t) (hm : t < mid r s) (hε : 0 < ε) :
    ∀ᶠ X in large r s d, offset X ≤ 2*t * secondZ X + ε := by
  obtain ⟨B,η,hB,hη,h⟩ := left_exp P sub ht hm
  let c := (2 * mid r s) * B
  filter_upwards [absorb_exp P c hη hε] with X he
  refine (show offset X ≤ offset X - firstDiff X by linarith only [weighted_sign P X]).trans (le_trans ?_ (add_le_add_right he _))
  unfold offset secondZ firstDiff
  rw [← sum_sub_distrib,mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have hw := W_nonneg X j
  have hx := mid_pos P.hr P.hs
  have he' : 0 ≤ c * exp (-(X.m:ℝ)*η) := by unfold c; positivity
  rcases le_total 0 (diff X j) with hg|hg
  · rw [abs_of_nonneg hg,mul_comm (diff X j),sub_self]
    positivity
  rw [abs_of_nonpos hg,show W X j * -diff X j - diff X j * W X j =
    2 * (-diff X j) * W X j by ring]
  rcases le_total (-diff X j) t with hb|hb
  · exact (mul_le_mul_of_nonneg_right (by gcongr) hw).trans (le_add_of_nonneg_right he')
  have hf := h X j hj (by unfold diff at hb; linarith)
  have he'' : -diff X j ≤ mid r s := by unfold diff; linarith [loc_nonneg X j]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left he'' (by norm_num : (0:ℝ) ≤ 2)) hf hw
    (by positivity)) ?_
  rw [← mul_assoc]
  exact le_add_of_nonneg_left (by positivity)

theorem offset_limit (P : Params r s d) (sub : (d:ℝ) < critical r s) :
    Tendsto offset (large r s d) (𝓝 0) := by
  let R := secondLimit r s d + 1
  have hR : 0 < R := by unfold R secondLimit; positivity
  refine rare (fun X => sum_nonneg fun j _ =>
    mul_nonneg (W_nonneg X j) (abs_nonneg _)) fun ε hε => ?_
  let t := min (mid r s/2) (ε/(4*R))
  have hm := mid_pos P.hr P.hs
  have ht : 0 < t := lt_min (half_pos hm) (by positivity)
  have hl : t < mid r s := (min_le_left _ _).trans_lt (half_lt_self hm)
  have hc : 2*t*R ≤ ε/2 := by
    have hu := (le_div_iff₀ (by positivity : 0 < 4*R)).mp
      (show t ≤ ε/(4*R) from min_le_right _ _)
    linarith
  filter_upwards [offset_control P sub ht hl (half_pos hε),
    wiring_second_upper P sub (show secondLimit r s d < R from lt_add_one _)] with X he hg
  rw [E_Y_sq P X] at hg
  exact he.trans_lt ((add_lt_add_left ((mul_lt_mul_of_pos_left hg (by positivity :
    0 < 2*t)).trans_le hc) _).trans_le (add_halves ε).le)

end
end Occupy.Planting
