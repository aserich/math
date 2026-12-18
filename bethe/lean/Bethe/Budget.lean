module
public import Bethe.Charges

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph
open scoped Classical

variable {G : Graph} {d R : ℕ} {η δ : ℝ}

def rateCost (d R : ℕ) (c η δ : ℝ) := (2*d/δ)*((2*Model.coeff c/η)/R)

theorem rateCost_nn (M : Model G) (d R : ℕ) (hη : 0 < η) (hδ : 0 < δ) :
    0 ≤ rateCost d R M.c η δ := by have := M.coeff_pos;unfold rateCost;positivity

namespace Step

variable (S : Step G) (M : Model G)

theorem far_point (hR : 0 < R) (hη : 0 < η) (hη' : η ≤ 1) (hb : M.AtLeast η)
    (hδ : 0 < δ) (i : G.V) :
    S.farPart M R δ i ≤
    (2/δ * (S.p M * (1-S.p M)) * ((2*Model.coeff M.c/η)/R * S.totalJump M)) * S.siteJump M i := by
  have hp := mul_nonneg (S.prob M).1 (sub_nonneg.mpr (S.prob M).2)
  have ha := S.site_nn M i
  have ht := S.total_nn M
  have hc := M.coeff_pos
  have hn : 0 ≤ (2/δ * (S.p M * (1-S.p M)) * ((2*Model.coeff M.c/η)/R * S.totalJump M)) *
      S.siteJump M i := by positivity
  unfold farPart
  split
  · exact hn
  next hh =>
    unfold kept
    split
    · exact hn
    have hs : S.siteJump M i ≤ (2*Model.coeff M.c/η)/R * S.totalJump M := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (R:ℝ)),mul_comm]
      exact S.separated M hη hη' hb hh
    refine (smooth_le (S.prob M) hδ ((M.plus_allowed _ _ _).unit M.hc)
      ((M.plus_allowed _ _ _).unit M.hc)).trans ?_
    change 2*(S.p M*(1-S.p M)*(S.siteJump M i)^2/δ) ≤ _
    have hl := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs ha)
      (show 0 ≤ 2/δ*(S.p M*(1-S.p M)) by positivity)
    convert hl using 1 <;> ring

theorem far_sum (hR : 0 < R) (hη : 0 < η) (hη' : η ≤ 1) (hb : M.AtLeast η)
    (hδ : 0 < δ) (d : ℕ) :
    d * (∑ i, S.farPart M R δ i) ≤ rateCost d R M.c η δ * S.drop M M.variance := by
  have hp := mul_nonneg (S.prob M).1 (sub_nonneg.mpr (S.prob M).2)
  have ht := S.total_nn M
  have hc := M.coeff_pos
  have hs := sum_le_sum (s:=univ) fun i _ => S.far_point M hR hη hη' hb hδ i
  rw [← Finset.mul_sum] at hs
  have hu : ∑ i, S.siteJump M i ≤ S.totalJump M := by
    rw [S.total_eq];exact le_add_of_nonneg_left (S.size_nn M)
  rw [budget,rateCost]
  exact (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
    (Nat.cast_nonneg d)).trans_eq (by ring)

/-- One entropy step. The input y is the actual drop at each edge.
Its three projections suffice. -/
theorem entropy_step (hd : G.bounded d) (hR : 0 < R) (hη : 0 < η) (hη' : η ≤ 1)
    (hb : M.AtLeast η) (hδ : 0 < δ) (y : G.E → ℝ)
    (hy : h (S.p M) ≤ y S.e) (hl : ∀ e, S.siteGain M (G.left e) ≤ y e)
    (hr : ∀ e, S.siteGain M (G.right e) ≤ y e) :
    h (S.p M) ≤ (∑ e, y e) - (∑ i, ((G.degree i:ℝ)-1)*S.siteGain M i) +
      S.drop M (M.reserve d R δ) + rateCost d R M.c η δ * S.drop M M.variance := by
  have he := oriented_edge S.e _ (S.near_nn M R hδ) (S.near_forest M R δ) y _ hy
    (fun e => (S.near_le M R hδ _).trans (hl e)) (fun e => (S.near_le M R hδ _).trans (hr e))
  linarith only [he,S.far_sum M hR hη hη' hb hδ d,S.charge_total M hd R hδ]

end Step
end
end Bethe
