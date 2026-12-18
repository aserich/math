module
public import Bethe.Derivative

@[expose] public section
namespace Bethe.ResponseBound
noncomputable section
open Finset Real Filter Topology
open scoped Classical

open scoped ENNReal

variable {c w u : ℝ}

def a (c w : ℝ) := √((1+w)*(c+w)/c)
def rate (c w : ℝ) := (a c w-1)/(a c w+1)
def center (c w : ℝ) := log (c*a c w/(1+w))

theorem square (hc : 0 < c) (hw : 0 ≤ w) :
    c*(a c w)^2 = (1+w)*(c+w) := by
  rw [a,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hc.ne']

theorem large (hc : 0 < c) (hw : 0 ≤ w) : 1 ≤ a c w := by
  have he := square hc hw
  have h : 0 ≤ a c w := Real.sqrt_nonneg _
  have hf : 1 ≤ a c w ^ 2 := le_of_mul_le_mul_left (by nlinarith) hc
  nlinarith

theorem nonnegative (hc : 0 < c) (hw : 0 ≤ w) : 0 ≤ rate c w :=
  let he := large hc hw
  div_nonneg (by linarith) (by linarith)

theorem identity (hc : 0 < c) (hw : 0 ≤ w) (u : ℝ) :
    (gDen c w u - c * (a c w+1)^2) * ((1+w)*exp u) = ((1+w)*exp u-c*a c w)^2 := by
  have he := square hc hw
  rw [mul_comm _ (exp u),← mul_assoc,sub_mul,gDen_mul]
  linear_combination -((1+w)*exp u+c) * he

theorem dg_le (hc : 0 < c) (hw : 0 ≤ w) (u : ℝ) : dg c w u ≤ rate c w := by
  have he := identity hc hw u
  have hp := large hc hw
  have hk : 0 < a c w + 1 := by linarith
  have h : c*(a c w+1)^2 ≤ gDen c w u :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_left (he.symm ▸ sq_nonneg _) (by positivity))
  have hz : w*(1+c+w)/(c*(a c w+1)^2)=rate c w := by
    unfold rate
    field_simp
    linear_combination -(square hc hw)
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h).trans_eq hz

theorem center_nn (hc : 1 ≤ c) (hw : 0 ≤ w) :
    0 ≤ center c w := by
  have hp := zero_lt_one.trans_le hc
  have ha := large hp hw
  apply log_nonneg
  rw [le_div_iff₀ (by positivity),one_mul]
  have hs : (1+w)^2 ≤ (c*a c w)^2 := by
    rw [mul_pow,sq c,mul_assoc,square hp hw]
    have he := mul_le_mul_of_nonneg_left (show 1+w ≤ c+w by linarith) (show 0 ≤ 1+w by positivity)
    exact (by rw [sq];exact he.trans (le_mul_of_one_le_left (by positivity) hc))
  nlinarith only [hs,mul_nonneg hp.le (zero_le_one.trans ha),hw]

theorem reaches (hc : 0 < c) (hw : 0 ≤ w) :
    dg c w (center c w) = rate c w := by
  have hp := zero_lt_one.trans_le (large hc hw)
  have he := identity hc hw (center c w)
  have hx : (1+w)*exp (center c w) = c*a c w := by
    rw [center,exp_log (by positivity),mul_div_cancel₀ _ (by positivity)]
  rw [hx,sub_self,zero_pow (by decide)] at he
  have ht := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by positivity))
  rw [dg,ht,rate]
  field_simp
  linear_combination -(square hc hw)

theorem maximum (hc : 1 ≤ c) (hw : 0 ≤ w) :
    IsGreatest ((fun v => deriv (g c w) v) '' Set.Ici 0) (rate c w) := by
  have hp := zero_lt_one.trans_le hc
  refine ⟨⟨center c w,center_nn hc hw,(g_diff hp hw _).deriv.trans (reaches hp hw)⟩,?_⟩
  rintro _ ⟨v,_,rfl⟩
  exact (g_diff hp hw _).deriv.trans_le (dg_le hp hw v)

theorem contraction (hc : 0 < c) (hw : 0 ≤ w) (hu : 0 ≤ u) :
    g c w u ≤ rate c w * u := by
  rcases hu.eq_or_lt with rfl|hp
  · simp
  obtain ⟨v,_,he⟩ := exists_hasDerivAt_eq_slope (g c w) (dg c w) hp
    (fun t _ => (g_diff hc hw t).continuousAt.continuousWithinAt) (fun t _ => g_diff hc hw t)
  have h := dg_le hc hw v
  rw [he,g_zero,sub_zero,sub_zero] at h
  exact (div_le_iff₀ hp).mp h

theorem multiplier (hw : 0 ≤ w) (hs : w ≤ 33/25) :
    (40:ℝ)/13 * rate 2 w < 1 := by
  have h := square (by norm_num : (0:ℝ)<2) hw
  have ha := large (by norm_num : (0:ℝ)<2) hw
  have he := mul_le_mul (show 1+w ≤ 1+33/25 by linarith)
    (show 2+w ≤ 2+33/25 by linarith) (by linarith) (by norm_num)
  have ht : 27*a 2 w < 53 := by nlinarith only [he,h,ha]
  rw [rate,← mul_div_assoc,div_lt_iff₀ (by linarith)]
  linarith

end
end Bethe.ResponseBound
