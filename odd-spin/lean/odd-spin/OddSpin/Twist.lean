module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
The finite scalar inequalities in the odd perturbation.
The coefficients and powers here use the parameter a = tanh β.
Only the odd edge coefficient and the four positive site integrals
are needed for the algebraic part of the proof.
-/

namespace OddSpin.Twist

noncomputable section

def third (m : ℝ) : ℝ := m * (m-1) * (m-2) / 6

def scale (p : ℕ) (m : ℝ) : ℝ := (third m / m) ^ ((p:ℝ)⁻¹)

def first (p : ℕ) (m u a : ℝ) : ℝ :=
  u * scale p m * a ^ ((2:ℝ) / p)

theorem third_pos {m : ℝ} (hm : 0 < m) (hm' : m < 1) : 0 < third m := by
  rw [third, show m * (m-1) * (m-2) = m * (1-m) * (2-m) by ring]
  have h : 0 < 2-m := by linarith
  have g : 0 < 1-m := by linarith
  positivity

theorem first_pow {p : ℕ} (hp : 0 < p) {m u a : ℝ} (hm : 0 < m)
    (hm' : m < 1) (ha : 0 < a) :
    (first p m u a)^p = u^p * (third m / m) * a^2 := by
  have hr : 0 ≤ third m / m := (div_pos (third_pos hm hm') hm).le
  unfold first scale
  rw [mul_pow, mul_pow, Real.rpow_inv_natCast_pow hr hp.ne',
    ← Real.rpow_mul_natCast ha.le, div_mul_cancel₀ _ (by positivity : (p:ℝ) ≠ 0)]
  norm_cast

/-- Cancellation for every odd arity, with the actual fractional powers. -/
theorem cancel_13 {p : ℕ} (hp : Odd p) {a m u : ℝ} (ha : 0 < a)
    (hm : 0 < m) (hm' : m < 1) :
    m*a*(first p m u a)^p + third m*a^3*(-u)^p = 0 := by
  have hp0 : 0 < p := by obtain ⟨k,hk⟩ := hp; omega
  rw [first_pow hp0 hm hm' ha, hp.neg_pow]
  field_simp
  ring

/-- On a product of good roots the fifth coefficient vanishes as well. -/
theorem residual_135 {p : ℕ} (hp : Odd p) {a m u : ℝ} (ha : 0 < a)
    (hm : 0 < m) (hm' : m < 1) (b₅ T : ℝ) :
    m*a*(first p m u a)^p + third m*a^3*(-u)^p + b₅*a^5*(0:ℝ)^p + T = T := by
  have hp0 : 0 < p := by obtain ⟨k,hk⟩ := hp; omega
  rw [cancel_13 hp ha hm hm', zero_pow hp0.ne']
  ring

theorem mixed_coeff {m z : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) (hz : |z| ≤ 1) :
    m^2 ≤ m*(1+(m-1)*z^2) := by
  have hz' : 0 ≤ 1-z^2 := by
    rcases abs_le.mp hz with ⟨hl,hu⟩
    nlinarith [mul_nonneg (show 0 ≤ 1-z by linarith) (show 0 ≤ 1+z by linarith)]
  nlinarith [mul_nonneg (mul_nonneg hm (sub_nonneg.mpr hm')) hz']

/-- The order of the mixed term, before squaring it for the Jensen deficit. -/
theorem mixed_scale {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 < a) (m u : ℝ) :
    a^2 * first p m u a ^ (2*(p-1)) =
      (u * scale p m)^(2*(p-1)) * a ^ ((6:ℝ)-4/p) := by
  unfold first
  rw [mul_pow, ← Real.rpow_mul_natCast ha.le]
  have hid : (6:ℝ)-4/p = 2+(2/(p:ℝ))*↑(2*(p-1)) := by
    rw [Nat.cast_mul, Nat.cast_sub hp, Nat.cast_one, Nat.cast_ofNat]
    have hn : (p:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [hid, Real.rpow_add ha, Real.rpow_two]
  ring

/-- Conditional odd projection at the edge, with the normalizing coefficient. -/
def edgeGap (m I D : ℝ) : ℝ :=
  -(Real.log (1-D^2/I^2))/(2*m)

theorem log_pair_identity {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log ((x+y)/2) - (Real.log x + Real.log y)/2 =
      -Real.log (1-((x-y)/2)^2/((x+y)/2)^2)/2 := by
  have hh : 0 < (x+y)/2 := by positivity
  have h : 1-((x-y)/2)^2/((x+y)/2)^2 = (x*y)/((x+y)/2)^2 := by
    field_simp
    ring
  rw [h, Real.log_div (mul_pos hx hy).ne' (pow_ne_zero 2 hh.ne'), Real.log_mul hx.ne' hy.ne',
      Real.log_pow]
  push_cast
  ring

theorem edge_identity {m I D : ℝ} (hl : 0 < I+D) (hr : 0 < I-D) :
    (Real.log I - (Real.log (I+D) + Real.log (I-D))/2)/m = edgeGap m I D := by
  have h := log_pair_identity hl hr
  rw [show (I+D+(I-D))/2 = I by ring, show (I+D-(I-D))/2 = D by ring] at h
  rw [h, edgeGap]
  ring

theorem logDeficit {s : ℝ} (h : 0 ≤ s) (h' : s ≤ 1/2) :
    s ≤ -Real.log (1-s) ∧ -Real.log (1-s) ≤ 2*s := by
  have hp : 0 < 1-s := by linarith
  have ha := Real.log_le_sub_one_of_pos hp
  have hb := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hb
  refine ⟨by linarith, hb.trans ?_⟩
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hp]
  nlinarith

theorem edge_bound {m I D a : ℝ} (hm : 1/2 ≤ m) (hI : 1/2 ≤ I)
    (ha : 0 < a) (ha' : a ≤ 1/8) (hD : |D| ≤ 2*a^7) :
    0 ≤ edgeGap m I D ∧ edgeGap m I D ≤ 32*a^14 := by
  have hm0 : 0 < m := by linarith
  have hI0 : 0 < I := by linarith
  have hD' : D^2 ≤ 4*a^14 := by
    calc D^2 = |D|^2 := (sq_abs D).symm
      _ ≤ (2*a^7)^2 := by gcongr
      _ = _ := by ring
  have hb : D^2/I^2 ≤ 16*a^14 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right
      (show 1/4 ≤ I^2 by nlinarith) (show 0 ≤ 16*a^14 by positivity)]
  have hs : D^2/I^2 ≤ 1/2 := by
    refine hb.trans ?_
    have : a^14 ≤ (1/8:ℝ)^14 := by gcongr
    linarith
  have hh := logDeficit (by positivity) hs
  unfold edgeGap
  refine ⟨div_nonneg ((show 0 ≤ D^2/I^2 by positivity).trans hh.1) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ 2*m by linarith)
    (show 0 ≤ 32*a^14 by positivity)]

end
end OddSpin.Twist

