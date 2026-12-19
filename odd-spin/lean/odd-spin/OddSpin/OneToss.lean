module
public import OddSpin.Euler

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Heat
noncomputable section
open Real Set OneStep


/-! # One-step error in the symmetric walk -/

variable {f u v w : ℝ → ℝ} {C h t : ℝ}

def toss (h : ℝ) (f : ℝ → ℝ) (x : ℝ) := (f (x+h)+f (x+ -h))/2
def thirdMass := ∫ z, |cosh z*z^3| ∂normal 1
def noiseCost := exp 1+2*thirdMass

lemma thirdMass_nn : 0 ≤ thirdMass := integral_nonneg (fun _ => abs_nonneg _)
lemma noiseCost_nn : 0 ≤ noiseCost := add_nonneg (exp_pos _).le
  (mul_nonneg (by norm_num) thirdMass_nn)

lemma poly_int (a b d h : ℝ) :
    Integrable (fun z => poly2 a b d (h*z)) (normal 1) ∧
    (∫ z, poly2 a b d (h*z) ∂normal 1) = a+d*h^2/2 := by
  have h₁ : (∫ z : ℝ, z ∂normal 1) = 0 := by
    simpa using stein (eg_const 1) (eg_const 0) (fun z => hasDerivAt_const z 1)
  have h₂ : (∫ z : ℝ, z^2 ∂normal 1) = 1 := by
    simpa [sq] using stein eg_id (eg_const 1) hasDerivAt_id'
  have he : (fun z => poly2 a b d (h*z)) = fun z => a+b*h*z+(d*h^2/2)*z^2 := by
    funext z; unfold poly2; ring
  rw [he]
  have i₁ := (eg_id.int 1).const_mul (b*h)
  have i₂ := ((eg_id.pow 2).int 1).const_mul (d*h^2/2)
  have i₀ := integrable_const (μ:=normal 1) a
  refine ⟨(i₀.add i₁).add i₂,?_⟩
  rw [integral_add (f:=fun z => a+b*h*z) (i₀.add i₁) i₂,integral_add i₀ i₁]
  simp [integral_const_mul,h₂]
  rw [integral_const_mul,h₁,mul_zero]

lemma Three.local_heat (hf : Three f u v w C) (hh : h ∈ Icc (0:ℝ) 1) (x : ℝ) :
    |H (h^2) f x - (f x + v x*h^2/2)| ≤ C*cosh x*h^3*(2*thirdMass) := by
  have hi := (hf.ef.affine x h).int 1
  have hc := hf.nn
  have hp := cosh_pos x
  have hh₀ := hh.1
  have hp' := poly_int (f x) (u x) (v x) h
  rw [H,sqrt_sq hh.1,← hp'.2,←integral_sub hi hp'.1,←mul_assoc,thirdMass,←integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono ((hi.sub hp'.1).abs)
    (((egcosh.mul (eg_id.pow 3)).int 1).abs.const_mul _) ?_)
  intro z
  dsimp only
  refine (hf.taylor x (h*z)).trans ?_
  rw [abs_mul,abs_of_nonneg hh₀,mul_pow,abs_mul,abs_of_pos (cosh_pos _),abs_pow]
  have he := (exp_le_exp.mpr (mul_le_of_le_one_left (abs_nonneg z) hh.2)).trans
    (exp_abs_cosh z)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity : 0≤C*cosh x))
    (by positivity : 0≤h^3*|z|^3)).trans_eq (by ring)

lemma Three.local_toss (hf : Three f u v w C) (hh : h ∈ Icc (0:ℝ) 1) (x : ℝ) :
    |toss h f x - (f x + v x*h^2/2)| ≤ C*cosh x*h^3*exp 1 := by
  have h₁ := hf.taylor x h
  have h₂ := hf.taylor x (-h)
  rw [abs_neg] at h₂
  rw [abs_of_nonneg hh.1] at h₁ h₂
  have hc := hf.nn
  have hp := cosh_pos x
  have h₀ := hh.1
  have hm := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hh.2)
    (show 0 ≤ C*cosh x*h^3 by positivity)
  unfold poly2 at h₁ h₂
  unfold toss
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

lemma Three.compare (hf : Three f u v w C) (hh : h ∈ Icc (0:ℝ) 1) (x : ℝ) :
    |toss h f x - H (h^2) f x| ≤ C*cosh x*h^3*noiseCost := by
  refine (abs_sub_le _ (f x + v x*h^2/2) _).trans ?_
  rw [abs_sub_comm _ (H _ _ _),noiseCost,mul_add]
  exact add_le_add (hf.local_toss hh x) (hf.local_heat hh x)


end
end OddSpin.Heat
