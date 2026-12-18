module
public import Bethe.Fourth

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph
open scoped Classical

/-- Explicit uniform constants for the fourth-root estimate. -/
def goodCost (d : ℕ) (c : ℝ) :=
  5*d + 64*d*Model.coeff c*(d+1:ℝ) + ((d:ℝ)+1)*decay c*32
def badCost (d : ℕ) (c : ℝ) :=
  d*log 2 + ((d:ℝ)+1)*decay c
def upperC (d : ℕ) (c : ℝ) := goodCost d c + badCost d c + 1 + 2*d

namespace Model
variable {G : Graph} (M : Model G) {d R : ℕ}

theorem goodCost_nn (d : ℕ) : 0 ≤ goodCost d M.c := by
  have := M.coeff_pos; have := decay_pos M.hc; unfold goodCost; positivity

theorem badCost_nn (d : ℕ) : 0 ≤ badCost d M.c := by
  have ht : 0 ≤ log 2 := log_nonneg (by norm_num)
  have := decay_pos M.hc;unfold badCost; positivity

theorem upperC_pos (d : ℕ) : 0 < upperC d M.c := by
  have := M.goodCost_nn d; have := M.badCost_nn d; unfold upperC; positivity

theorem actual_bound (hd : G.bounded d) (hr : 0 < R) (hb : M.AtLeast (eta R))
    (hv : M.variance univ ∅ ≤ (G.m+G.n)/eta R) :
    M.pressure ≤ M.actual + goodCost d M.c * eps R + badCost d M.c * (G.badN (2*R+6)/G.n) := by
  have ha := M.budget_bound hd hr (eta_pos hr) (eta_le hr) hb (delta_pos hr) (delta_le hr)
  have h1 := mul_le_mul_of_nonneg_left (loss_scale hr) (show 0 ≤ (d:ℝ)*G.n from
    mul_nonneg (Nat.cast_nonneg _) G.n_pos.le)
  have h2 : rateCost d R M.c (eta R) (delta R) * M.variance univ ∅ ≤
      64*d*coeff M.c*eps R * ((d:ℝ)*G.n+G.n) := by
    have hx := mul_le_mul_of_nonneg_left (hv.trans (div_le_div_of_nonneg_right
      (add_le_add (degree_m hd) le_rfl) (eta_pos hr).le))
      (rateCost_nn M d R (eta_pos hr) (delta_pos hr))
    rwa [← mul_div_assoc,← div_mul_eq_mul_div,cost_scale hr] at hx
  have h3 := mul_le_mul_of_nonneg_left (exp_scale hr)
    (show 0 ≤ ((d:ℝ)+1)*decay M.c*G.n by have := decay_pos M.hc;have := G.n_pos;positivity)
  rw [add_assoc]
  refine ha.trans (add_le_add le_rfl ?_)
  unfold residual goodCost badCost
  field_simp [G.n_pos]
  linarith only [h1,h2,h3]

/-- Simultaneous finite estimate for the maximum and the actual beliefs,
with w ↦ exp(s)w and b ↦ b+s. -/
theorem finite_upper (hd : G.bounded d) (hr : 0 < R) :
    M.pressure ≤ M.bethe + upperC d M.c * (eps R + G.badN (2*R+6)/G.n) ∧
    ∃ s : ℝ, ∃ hs : 0 ≤ s, s ≤ 2 * eps R ∧
      M.pressure - upperC d M.c * (eps R + G.badN (2*R+6)/G.n) ≤ (M.tilt s hs).actual := by
  obtain ⟨s,hs,h1,h2,hv⟩ := M.choose_tilt (eta_pos hr)
  have hb : (M.tilt s hs).AtLeast (eta R) := fun i => h1.trans (le_add_of_nonneg_left (M.hb i))
  have h := (M.tilt s hs).actual_bound hd hr hb hv
  change (M.tilt s hs).pressure ≤ (M.tilt s hs).actual + goodCost d M.c * eps R +
    badCost d M.c * (G.badN (2*R+6)/G.n) at h
  have hp := M.tilt_pressure hd hs
  have hk := (M.tilt s hs).actual_le.trans (M.tilt_bethe hd hs)
  have hn : 0 ≤ G.badN (2*R+6)/G.n := div_nonneg (badN_nn _ _) G.n_pos.le
  have h3 : s ≤ eps R := by unfold eta at h2; linarith
  have he := eps_pos hr
  have h4 := mul_nonneg (M.badCost_nn d) he.le
  have h5 := mul_nonneg (M.goodCost_nn d) hn
  have h6 := mul_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ)) hn
  have h7 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg d : 0 ≤ (d:ℝ))
  unfold upperC
  constructor
  · linarith only [h,hp,hk,hn,h3,h4,h5,h6,h7]
  refine ⟨s,hs,by linarith only [he,h3],?_⟩
  linarith only [h,hp,hn,h3,h4,h5,h6,h7,he,mul_nonneg (Nat.cast_nonneg d) he.le]

end Model
end
end Bethe
