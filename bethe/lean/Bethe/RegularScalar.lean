module
public import Bethe.GWFactors
public import Bethe.ResponseDiff

@[expose] public section
namespace Bethe.Regular
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c d w v h y u r s t a b : ℝ}


/-- The parameter here is v = u / (d-1), with ρ = exp u. -/
def rho (d v : ℝ) := exp ((d-1)*v)
def A (c w r : ℝ) := (r+c)^2+w*(r^2+c)
def Q (d c v : ℝ) := exp (d*v)+c
def phi (d c w v : ℝ) := d/2 * log (A c w (rho d v)) - (d-1)*log (Q d c v)

/-- Same objective in the original ratio coordinate. -/
def Phi (d c w r : ℝ) := d/2 * log (A c w r) - (d-1)*log (r^(d/(d-1))+c)

def defect (d c w v : ℝ) :=
  (1+w)*rho d v + c - exp (d*v) - (c+w)*exp v

def slope (d c w v : ℝ) :=
  (d-1)*(1+w)*exp ((d-2)*v) - d*rho d v - (c+w)

def curvature (d w v : ℝ) := (d-2)*(1+w) - d*exp v

theorem rho_pos (d v : ℝ) : 0 < rho d v := exp_pos _
theorem rho_one (hd : 1 < d) (hv : 0 ≤ v) : 1 ≤ rho d v :=
  one_le_exp_iff.mpr (mul_nonneg (by linarith) hv)
theorem rho_mono (hd : 1 < d) : StrictMono (rho d) :=
  fun _ _ h => exp_lt_exp.mpr (mul_lt_mul_of_pos_left h (by linarith))

@[simp] theorem rho_zero (d : ℝ) : rho d 0 = 1 := by simp [rho]
@[simp] theorem defect_zero (d c w : ℝ) : defect d c w 0 = 0 := by simp [defect];ring

theorem A_pos (hc : 0 < c) (hw : 0 ≤ w) (hr : 0 < r) : 0 < A c w r := by
  unfold A; positivity

theorem Q_pos (hc : 0 < c) (d v : ℝ) : 0 < Q d c v := by
  unfold Q; positivity

theorem rho_mul (d v : ℝ) : rho d v * exp v = exp (d*v) := by
  rw [rho,← exp_add];congr 1;ring

theorem phi_coord (hd : 1 < d) (c w v : ℝ) :
    Phi d c w (rho d v) = phi d c w v := by
  rw [Phi,phi,rho,Real.rpow_def_of_pos (exp_pos _),log_exp,Q]
  have h : d-1 ≠ 0 := by linarith
  rw [show (d-1)*v*(d/(d-1))=d*v by field_simp]

theorem defect_ratio (d c w v : ℝ) :
    defect d c w v = (1+w)*rho d v + c - exp v*(rho d v+c+w) := by
  rw [defect,← rho_mul];ring

theorem defect_iff (hc : 0 < c) (hw : 0 ≤ w) (d v : ℝ) :
    defect d c w v = 0 ↔ g c w ((d-1)*v) = v := by
  have hr := rho_pos d v
  rw [defect_ratio,sub_eq_zero,← div_eq_iff (by positivity : rho d v+c+w ≠ 0)]
  change _ ↔ log (((1+w)*rho d v+c)/(rho d v+c+w)) = v
  constructor
  · intro h; rw [h,log_exp]
  intro h; exact (exp_log (show 0 < ((1+w)*rho d v+c)/(rho d v+c+w) by positivity)).symm.trans (congrArg exp h)

theorem rho_deriv (d v : ℝ) :
    HasDerivAt (rho d) ((d-1)*rho d v) v := by
  have he := ((hasDerivAt_id' v).const_mul (d-1)).exp
  unfold rho
  simpa only [mul_one,mul_comm (d-1) (exp _)] using he

theorem expon_deriv (d v : ℝ) :
    HasDerivAt (fun t => exp (d*t)) (d*exp (d*v)) v := by
  simpa only [mul_one,mul_comm d (exp _)] using ((hasDerivAt_id' v).const_mul d).exp

theorem defect_deriv (d c w v : ℝ) :
    HasDerivAt (defect d c w) (exp v * slope d c w v) v := by
  have he := ((((rho_deriv d v).const_mul (1+w)).add_const c).sub
    (expon_deriv d v)).sub ((hasDerivAt_exp v).const_mul (c+w))
  convert he using 1
  · rfl
  unfold slope
  have ha : exp ((d-2)*v)*exp v = rho d v := by rw [rho,← exp_add]; congr 1;ring
  rw [← rho_mul d v,← ha]
  ring

theorem slope_deriv (d c w v : ℝ) :
    HasDerivAt (slope d c w) ((d-1)*exp ((d-2)*v)*curvature d w v) v := by
  have he := ((((expon_deriv (d-2) v).const_mul ((d-1)*(1+w))).sub
    ((rho_deriv d v).const_mul d)).sub_const (c+w))
  convert he using 1
  · rfl
  have ha : exp ((d-2)*v)*exp v = rho d v := by rw [rho,← exp_add]; congr 1;ring
  rw [curvature,← ha]
  ring

end
end Bethe.Regular
