module
public import Bethe.RegularRoots

@[expose] public section
namespace Bethe.Regular
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c d w v h y u r s t a b : ℝ}


def shift (d c : ℝ) := log c / d
def critical (d c : ℝ) := (c-1) / (c ^ (1-2/d) - 1) - 1
def linear (d c : ℝ) := (1+c)/(d-2)

theorem shift_pos (hd : 2 < d) (hc : 1 < c) : 0 < shift d c :=
  div_pos (log_pos hc) (by linarith)

theorem shift_eq (hd : 2 < d) (hc : 0 < c) : exp (d*shift d c) = c := by
  rw [shift,mul_div_cancel₀ _ (by linarith : d ≠ 0),exp_log hc]

theorem powers (hd : 2 < d) (hc : 1 < c) :
    1 < c^(1-2/d) ∧ c^(1-2/d) < c := by
  have hd0 : 0 < d := by linarith
  have h : 0 < 1-2/d := sub_pos.mpr ((div_lt_one hd0).mpr hd)
  exact ⟨one_lt_rpow hc h,Real.rpow_lt_self_of_one_lt hc
    (sub_lt_self _ (div_pos (by norm_num) hd0))⟩

theorem critical_pos (hd : 2 < d) (hc : 1 < c) : 0 < critical d c := by
  obtain ⟨hl,hr⟩ := powers hd hc
  rw [critical, sub_pos,lt_div_iff₀ (by linarith)]
  linarith

theorem critical_eq (hd : 2 < d) (hc : 1 < c) :
    (1+critical d c)*c = (c+critical d c)*exp (2*shift d c) := by
  have h1 := (powers hd hc).1
  have h2 : (1+critical d c)*c^(1-2/d) = c+critical d c := by
    unfold critical
    generalize c^(1-2/d) = a at h1 ⊢
    have he : a-1 ≠ 0 := by linarith
    field_simp
    ring
  have h3 : c^(1-2/d) * exp (2*shift d c) = c := by
    rw [rpow_def_of_pos (by linarith : 0 < c),← exp_add,shift,
      show log c*(1-2/d)+2*(log c/d)=log c by ring,exp_log (by linarith)]
  rw [← h2,mul_assoc,h3]

theorem mid_defect {z : ℝ} (hz : exp (d*z) = c)
    (he : (1+w)*c = (c+w)*exp (2*z)) : defect d c w z = 0 := by
  have hh : rho d z * exp z = c := (rho_mul d z).trans hz
  rw [two_mul,exp_add] at he
  rw [defect,hz]
  apply mul_right_cancel₀ (exp_pos z).ne'
  linear_combination he + (1+w)*hh

theorem high_rho {z : ℝ} (hz : exp (d*z) = c)
    (he : (1+w)*c = (c+w)*exp (2*z)) :
    (1+w)*rho d (2*z) = c*(c+w) := by
  have hh : rho d (2*z)*exp (2*z) = c^2 := by
    rw [rho_mul,show d*(2*z)=d*z+d*z by ring,exp_add,hz,sq]
  apply mul_right_cancel₀ (exp_pos (2*z)).ne'
  rw [mul_assoc,hh,mul_assoc,← he];ring

theorem high_defect {z : ℝ} (hz : exp (d*z) = c)
    (he : (1+w)*c = (c+w)*exp (2*z)) : defect d c w (2*z) = 0 := by
  rw [defect,high_rho hz he,← he,show d*(2*z)=d*z+d*z by ring,exp_add,hz]
  ring

theorem high_A {z : ℝ} (hz : exp (d*z) = c)
    (he : (1+w)*c = (c+w)*exp (2*z)) :
    A c w (rho d (2*z)) = rho d (2*z)*A c w 1 := by
  unfold A
  linear_combination (rho d (2*z)-1) * high_rho hz he

theorem high_phi {z : ℝ} (hc : 0 < c) (hw : 0 ≤ w) (hz : exp (d*z) = c)
    (he : (1+w)*c = (c+w)*exp (2*z)) : phi d c w (2*z) = phi d c w 0 := by
  have hA := A_pos hc hw (show (0:ℝ) < 1 by norm_num)
  have heq : Q d c (2*z) = c*(1+c) := by
    rw [Q,show d*(2*z)=d*z+d*z by ring,exp_add,hz];ring
  have hv : log c = d*z := by rw [← hz,log_exp]
  rw [phi,phi,high_A hz he,log_mul (rho_pos _ _).ne' hA.ne',heq,
    log_mul hc.ne' (by positivity),rho_zero,rho,log_exp,Q,mul_zero,exp_zero,hv]
  ring

end
end Bethe.Regular
