module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
open Real

namespace OddSpin.Regular
noncomputable section

/-! A one-level, positive-coordinate input whose degree-three cavity
response has a negative four-path coordinate. All expectations below
are finite sums. The child tilt exponent is 1/2. -/

def a : ℝ := 5/6

def input (f : ℝ → ℝ) : ℝ := (3*f 1 + 2*f (-1) + f (-a))/6

theorem input_nonnegative (k : ℕ) : 0 ≤ input (fun u => u^k) := by
  have ha : 0 ≤ a := by norm_num [a]
  have hb : a ≤ 1 := by norm_num [a]
  have hp : a^k ≤ 1 := pow_le_one₀ ha hb
  rcases Nat.even_or_odd k with h|h
  · simp only [input,h.neg_pow,one_pow]
    positivity
  · simp only [input,h.neg_pow,one_pow]
    linarith

def arm (f : ℝ → ℝ) : ℝ :=
  13*f a + 12*f (-a) + 4*f (a^2) + 6*f (-a^2) + f (a^3)

theorem arm_distribution (f : ℝ → ℝ) :
    input (fun u => input fun v => f (a*u*v)) = arm f/36 := by
  simp only [input,arm]
  ring_nf

def children (e d : ℝ) (k : ℕ) : ℝ :=
  arm fun u => arm fun v =>
    √(1+(e*u)*(d*v)) * (((e*u)+(d*v))/(1+(e*u)*(d*v)))^k

def tiltedMoment (e d : ℝ) (k : ℕ) : ℝ :=
  children e d k / children e d 0

def split (e d : ℝ) : ℝ := tiltedMoment e d 1 * tiltedMoment e d 3

def output : ℝ := (split 1 1 + split 1 (-1) + split (-1) 1 + split (-1) (-1))/4

private theorem sqrt_interval {x l h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h)
    (hl : l^2 ≤ x) (hu : x ≤ h^2) : l ≤ √x ∧ √x ≤ h := by
  constructor <;> nlinarith [Real.sqrt_nonneg x, Real.sq_sqrt hx]

theorem sqrt_61 : (1301708:ℝ)/1000000 ≤ √(61/(36:ℝ)) ∧
    √(61/(36:ℝ)) ≤ (1301709:ℝ)/1000000 := by
  apply sqrt_interval <;> norm_num

theorem sqrt_11 : (552770:ℝ)/1000000 ≤ √(11/(36:ℝ)) ∧
    √(11/(36:ℝ)) ≤ (552771:ℝ)/1000000 := by
  apply sqrt_interval <;> norm_num

theorem sqrt_341 : (1256464:ℝ)/1000000 ≤ √(341/(216:ℝ)) ∧
    √(341/(216:ℝ)) ≤ (1256465:ℝ)/1000000 := by
  apply sqrt_interval <;> norm_num

theorem sqrt_91 : (649073:ℝ)/1000000 ≤ √(91/(216:ℝ)) ∧
    √(91/(216:ℝ)) ≤ (649074:ℝ)/1000000 := by
  apply sqrt_interval <;> norm_num

theorem sqrt_1921 : (1217478:ℝ)/1000000 ≤ √(1921/(1296:ℝ)) ∧
    √(1921/(1296:ℝ)) ≤ (1217479:ℝ)/1000000 := by
  apply sqrt_interval <;> norm_num

theorem sqrt_671 : (719546:ℝ)/1000000 ≤ √(671/(1296:ℝ)) ∧
    √(671/(1296:ℝ)) ≤ (719547:ℝ)/1000000 := by
  apply sqrt_interval <;> norm_num

theorem sqrt_10901 : (1184009:ℝ)/1000000 ≤ √(10901/(7776:ℝ)) ∧
    √(10901/(7776:ℝ)) ≤ (1184010:ℝ)/1000000 := by
  apply sqrt_interval <;> norm_num

theorem sqrt_4651 : (773383:ℝ)/1000000 ≤ √(4651/(7776:ℝ)) ∧
    √(4651/(7776:ℝ)) ≤ (773384:ℝ)/1000000 := by
  apply sqrt_interval <;> norm_num

theorem sqrt_62281 : (1155377:ℝ)/1000000 ≤ √(62281/(46656:ℝ)) ∧
    √(62281/(46656:ℝ)) ≤ (1155378:ℝ)/1000000 := by
  apply sqrt_interval <;> norm_num

end
end OddSpin.Regular
