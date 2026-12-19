module

public import OddSpin.HjField

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real

namespace OddSpin.HJ
noncomputable section

structure Small (b : ℝ) : Prop where
  pos : 0 < b
  bound : b ≤ 1/1000000

def rho (b : ℝ) := b^12
def rate (b : ℝ) := b^3
def cross (b : ℝ) := 3/2*b^2
def variancePart (b x y : ℝ) := (x+y)^2+cross b*x*y
def occupied (b x y : ℝ) := rho b*(x+y)
def score (b x y : ℝ) :=
  2*(x+y)+b^2*x-occupied b x y*log 2-variancePart b x y -
    b*x*(1-occupied b x y)

def step (b x y : ℝ) :=
  if x+y ≤ 2 then b*x-(b*x)^2+320*(b*x)^3+2*rate b*(b*x) else b*x

def bound (b x y : ℝ) :=
  score b x y + rate b * variancePart b x y + (1-occupied b x y)*step b x y

namespace Small
variable {b : ℝ} (hb : Small b)
include hb

theorem unit : b ≤ 1 := by linarith [hb.bound]
theorem rate_pos : 0 < rate b := pow_pos hb.pos _
theorem rate_one : rate b ≤ 1 := pow_le_one₀ hb.pos.le hb.unit
theorem rate_tiny : rate b ≤ 1/8 := by
  exact (pow_le_of_le_one hb.pos.le hb.unit (by norm_num : (3:ℕ) ≠ 0)).trans
    (by linarith [hb.bound])
theorem rho_pos : 0 < rho b := pow_pos hb.pos _
theorem rho_tiny : rho b ≤ rate b := pow_le_pow_of_le_one hb.pos.le hb.unit (by decide)
theorem rho_one : rho b ≤ 1 := hb.rho_tiny.trans hb.rate_one
omit hb in
theorem cross_pos {b : ℝ} : 0 ≤ cross b := by unfold cross; positivity
theorem cross_one : cross b ≤ 1 := by
  unfold cross
  nlinarith [hb.pos,hb.bound]
end Small

variable {b x v : ℝ}

theorem variance_pos (hx : 0 ≤ x) (hv : 0 ≤ v) : 0 ≤ variancePart b x v := by
  unfold variancePart cross;positivity

theorem step_bound (hb : Small b) (hx : 0 ≤ x) (hv : 0 ≤ v) :
    (∫ z, oneMoment (b*x) (rate b) z ∂normal) ≤ exp (rate b*step b x v) := by
  have ha := mul_nonneg hb.pos.le hx
  unfold step
  split
  next h => exact one_small ha (by nlinarith [hb.bound,hb.pos]) hb.rate_pos.le hb.rate_one
  next =>
    rw [mul_comm (rate b)]
    exact one_large ha hb.rate_pos.le hb.rate_one

theorem well (hb : Small b) (hx : 0 ≤ x) (hv : 0 ≤ v) (hn : x+v ≤ 2) :
    2*(x+v)+b^2*x-variancePart b x v-(b*x)^2 ≤ 1+rate b := by
  have h := mul_nonneg (sq_nonneg b) (mul_nonneg hx hv)
  have hc : b^4*x^2 ≤ 4*rate b := by
    have hu : x^2 ≤ 4 := by nlinarith
    unfold rate
    linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ b^4 by positivity),
      pow_le_pow_of_le_one hb.pos.le hb.unit (by decide : 3 ≤ 4)]
  unfold variancePart cross
  linarith [sq_nonneg (x+v-1+b^2*x/2)]

theorem error_small (hb : Small b) (hx : 0 ≤ x) (hv : 0 ≤ v)
    (hn : x+v ≤ 2) :
    occupied b x v*(b*x)^2 +
    (1-occupied b x v)*(320*(b*x)^3+2*rate b*(b*x)) ≤ 2572*rate b := by
  have hp := hb.pos
  have hr := hb.rate_pos
  have h1 : 0 ≤ occupied b x v := mul_nonneg hb.rho_pos.le (add_nonneg hx hv)
  have h2 : occupied b x v ≤ 2*rate b := by
    unfold occupied
    nlinarith [hb.rho_pos,hb.rho_tiny]
  have h3 : b*x ≤ 2 := by nlinarith [hb.unit]
  have h4 : 0 ≤ b*x := by positivity
  have h5 : (b*x)^3 ≤ 8*rate b := by
    unfold rate
    linarith [pow_le_pow_left₀ h4 (show b*x ≤ 2*b by nlinarith) 3]
  have h6 : 0 ≤ (320*(b*x)^3+2*rate b*(b*x)) := by positivity
  linarith [mul_le_mul_of_nonneg_left (show (b*x)^2 ≤ 4 by nlinarith) h1,
    mul_le_mul_of_nonneg_left h3 hr.le, mul_nonneg h1 h6]

theorem profile (hb : Small b) (hx : 0 ≤ x) (hv : 0 ≤ v) :
    bound b x v ≤ 1+2800*rate b-rate b*(x+v) := by
  have hr := hb.rate_pos
  have hc := mul_nonneg (mul_nonneg (Small.cross_pos (b:=b)) hx) hv
  have h1 := mul_nonneg (show 0 ≤ occupied b x v from
    mul_nonneg hb.rho_pos.le (add_nonneg hx hv)) (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  unfold bound score step
  split
  next hn =>
    have hu : variancePart b x v ≤ 8 := by
      unfold variancePart
      linarith [mul_le_mul_of_nonneg_right hb.cross_one (mul_nonneg hx hv),
        sq_nonneg (x-v),pow_le_pow_left₀ (add_nonneg hx hv) hn 2]
    linarith [well hb hx hv hn,error_small hb hx hv hn,
      mul_le_mul_of_nonneg_left hu hr.le,mul_le_mul_of_nonneg_left hn hr.le]
  next hn =>
    have hu : (x+v)^2 ≤ variancePart b x v := by unfold variancePart;linarith
    have h2 : b^2 ≤ 1/16 := by nlinarith [hb.bound,hb.pos]
    have h3 : rate b ≤ 1/8 := hb.rate_tiny
    have h4 : 0 ≤ x+v := add_nonneg hx hv
    linarith [mul_le_mul_of_nonneg_right h2 hx,
      mul_le_mul_of_nonneg_right h3 (variance_pos (b:=b) hx hv),
      mul_le_mul_of_nonneg_right h3 h4,
      mul_nonneg (show 0 ≤ x+v-2 by linarith) h4,
      sq_nonneg (x+v-2)]

theorem margin (hb : Small b) :
    1+2800*rate b+4*rate b ≤ 1+b^2/256 := by
  unfold rate
  linarith [mul_le_mul_of_nonneg_left hb.bound (sq_nonneg b),sq_nonneg b]

end
end OddSpin.HJ

