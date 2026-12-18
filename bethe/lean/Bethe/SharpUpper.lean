module
public import Bethe.ClipBudget

@[expose] public section
namespace Bethe.Clip
noncomputable section
open Finset Real
open scoped Classical

def eps (R : ℕ) := (1/(R:ℝ)) ^ (1/4:ℝ)
def eta (R : ℕ) := eps R / 2
def delta (R : ℕ) := 1/(4 * R * (eps R)^3)

variable {R : ℕ}

theorem eps_pos (hr : 0 < R) : 0 < eps R := by
  exact Real.rpow_pos_of_pos (by positivity) _

theorem eps_pow (hr : 0 < R) : (eps R)^4 = 1 / R := by
  unfold eps
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem eps_eq (hr : 0 < R) : (eps R)^4 * R = 1 := by
  rw [eps_pow hr,div_mul_cancel₀ _ (by positivity)]

theorem eps_two (hr : 0 < R) : eps R ≤ 2 := by
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by norm_num)
  rw [eps_pow hr,div_le_iff₀ (by positivity : (0:ℝ) < R)]
  have h : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R from hr)
  linarith
theorem eta_pos (hr : 0 < R) : 0 < eta R := half_pos (eps_pos hr)
theorem eta_le (hr : 0 < R) : eta R ≤ 1 := by unfold eta; linarith only [eps_two hr]
theorem delta_pos (hr : 0 < R) : 0 < delta R := by have := eps_pos hr;unfold delta;positivity


theorem delta_eq (hr : 0 < R) : delta R = eps R / 4 := by
  have := eps_pos hr
  unfold delta
  field_simp
  linarith only [eps_eq hr]
theorem delta_le (hr : 0 < R) : delta R ≤ 1 := by
  linarith only [delta_eq hr,eps_two hr]
theorem loss_scale (hr : 0 < R) : lossCap (delta R) ≤ 5 * eps R := by
  unfold lossCap
  linarith only [delta_eq hr,eps_pos hr]
theorem exp_scale (hr : 0 < R) : exp (-(eta R * R / 2)) ≤ 32*eps R := by
  have he := eps_pos hr
  have hn : 0 < eta R * R / 2 := by have := eta_pos hr; positivity
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h2 := pow_le_pow_left₀ he.le (eps_two hr) 2
  have ht := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (eps R)^2 * R by positivity)
  have hl : 1 ≤ (eta R * R / 2)*(32*eps R) := by
    unfold eta
    linarith only [ht,eps_eq hr]
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (eta R * R / 2))
    (show 0 ≤ 32*eps R by positivity)
  linarith only [hl,hh,he]

theorem cost_scale (hr : 0 < R) (d : ℕ) (c : ℝ) :
    rateCost d R c (eta R) (delta R) / eta R = 64*d*Model.coeff c*eps R := by
  have := eps_pos hr
  unfold rateCost eta delta
  field_simp
  ring

end
end Bethe.Clip
namespace Bethe.Model
noncomputable section
open Finset Real Graph
open scoped Classical
variable {G : Graph} (M : Model G) {d R g : ℕ}
theorem sharp_actual (hd : G.bounded d) (hr : 0 < R) (hb : M.AtLeast (Clip.eta R))
    (hv : M.variance univ ∅ ≤ (G.m+G.n)/Clip.eta R) :
    M.pressure ≤ M.actual + goodCost d M.c * Clip.eps R + badCost d M.c * (G.badN (2*R+6)/G.n) := by
  have ha := M.clip_budget_bound hd hr (Clip.eta_pos hr) (Clip.eta_le hr) hb (Clip.delta_pos hr) (Clip.delta_le hr)
  have h1 := mul_le_mul_of_nonneg_left (Clip.loss_scale hr) (show 0 ≤ (d:ℝ)*G.n from
    mul_nonneg (Nat.cast_nonneg _) G.n_pos.le)
  have h2 : rateCost d R M.c (Clip.eta R) (Clip.delta R) * M.variance univ ∅ ≤
      64*d*coeff M.c*Clip.eps R * ((d:ℝ)*G.n+G.n) := by
    have hx := mul_le_mul_of_nonneg_left (hv.trans (div_le_div_of_nonneg_right
      (add_le_add (degree_m hd) le_rfl) (Clip.eta_pos hr).le))
      (rateCost_nn M d R (Clip.eta_pos hr) (Clip.delta_pos hr))
    rwa [← mul_div_assoc,← div_mul_eq_mul_div,Clip.cost_scale hr] at hx
  have h3 := mul_le_mul_of_nonneg_left (Clip.exp_scale hr)
    (show 0 ≤ ((d:ℝ)+1)*decay M.c*G.n by have := decay_pos M.hc;have := G.n_pos;positivity)
  rw [add_assoc]
  refine ha.trans (add_le_add le_rfl ?_)
  unfold residual goodCost badCost
  field_simp [G.n_pos]
  linarith only [h1,h2,h3]

/-- Simultaneous finite estimate for the maximum and the actual beliefs,
with w ↦ exp(s)w and b ↦ b+s. -/
theorem sharp_upper (hd : G.bounded d) (hr : 0 < R) :
    M.pressure ≤ M.bethe + upperC d M.c * (Clip.eps R + G.badN (2*R+6)/G.n) ∧
    ∃ s : ℝ, ∃ hs : 0 ≤ s, s ≤ 2 * Clip.eps R ∧
      M.pressure - upperC d M.c * (Clip.eps R + G.badN (2*R+6)/G.n) ≤ (M.tilt s hs).actual := by
  obtain ⟨s,hs,h1,h2,hv⟩ := M.choose_tilt (Clip.eta_pos hr)
  have hb : (M.tilt s hs).AtLeast (Clip.eta R) := fun i => h1.trans (le_add_of_nonneg_left (M.hb i))
  have h := (M.tilt s hs).sharp_actual hd hr hb hv
  change (M.tilt s hs).pressure ≤ (M.tilt s hs).actual + goodCost d M.c * Clip.eps R +
    badCost d M.c * (G.badN (2*R+6)/G.n) at h
  have hp := M.tilt_pressure hd hs
  have hk := (M.tilt s hs).actual_le.trans (M.tilt_bethe hd hs)
  have hn : 0 ≤ G.badN (2*R+6)/G.n := div_nonneg (badN_nn _ _) G.n_pos.le
  have h3 : s ≤ Clip.eps R := by unfold Clip.eta at h2; linarith
  have he := Clip.eps_pos hr
  have h4 := mul_nonneg (M.badCost_nn d) he.le
  have h5 := mul_nonneg (M.goodCost_nn d) hn
  have h6 := mul_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ)) hn
  have h7 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg d : 0 ≤ (d:ℝ))
  unfold upperC
  constructor
  · linarith only [h,hp,hk,hn,h3,h4,h5,h6,h7]
  refine ⟨s,hs,by linarith only [he,h3],?_⟩
  linarith only [h,hp,hn,h3,h4,h5,h6,h7,he,mul_nonneg (Nat.cast_nonneg d) he.le]

theorem sharp_girth (hd : G.bounded d) (hg : 3 ≤ g) (ht : G.GirthAtLeast g) :
    M.pressure - M.bethe ≤ 3*(upperC d M.c + log (1+M.c)) * Clip.eps g := by
  have hp := Clip.eps_pos (show 0 < g by omega)
  have hc := M.upperC_pos d
  have hq := log_nonneg (le_add_of_nonneg_right (a:=(1:ℝ)) M.hc.le)
  have h0 : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  rcases lt_or_ge g 18 with h|h
  · have hm : (1:ℝ)/3 ≤ Clip.eps g := by
      apply le_of_pow_le_pow_left₀ (n:=4) (by decide) hp.le
      rw [Clip.eps_pow (show 0 < g by omega),le_div_iff₀ h0]
      linarith only [show (g:ℝ)<18 by exact_mod_cast h]
    exact (gap_bounds M.hc M.hb M.hw).2.trans (by
      linarith only [mul_le_mul_of_nonneg_left hm hq,mul_pos hc hp])
  let r := g/18
  have hr : 0 < r := by unfold r;omega
  have hv : Clip.eps r ≤ 3*Clip.eps g := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
    rw [Clip.eps_pow hr,mul_pow,Clip.eps_pow (show 0 < g by omega),← mul_div_assoc,div_le_div_iff₀ (by positivity) h0]
    have he : (g:ℝ) ≤ 81*r := by exact_mod_cast (show g ≤ 81*r by unfold r;omega)
    linarith
  have hu := (M.sharp_upper hd hr).1
  rw [ht.bad_zero (by unfold r;omega : 2*(2*r+6)+1 < g),zero_div,add_zero] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hv hc.le,mul_nonneg hq hp.le]

end
end Bethe.Model
