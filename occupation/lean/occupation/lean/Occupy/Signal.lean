module
public import Occupy.TwoLaws
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {L l : ℕ}

def signal (k l : ℕ) := (-1/((k:ℝ)-1))^l
def sqSignal (k l : ℕ) := signal k l ^ 2
def odds (k l : ℕ) := (1+signal k l)⁻¹ - 1
def doubled (k l : ℕ) := (1+signal k l)^2 - 1

theorem signal_bound (hk : 3 ≤ k) (hl : 0 < l) : |signal k l| ≤ 1/2 := by
  have he : (3:ℝ) ≤ k := by exact_mod_cast hk
  have h : (0:ℝ) < k-1 := by linarith
  have hu : |(-1:ℝ)/(k-1)| ≤ 1/2 := by
    rw [abs_div,abs_of_pos h,abs_neg,abs_one,div_le_div_iff₀ h (by norm_num)]
    linarith
  rw [signal,abs_pow]
  exact (pow_le_of_le_one (abs_nonneg _) (hu.trans (by norm_num)) hl.ne').trans hu

theorem signal_pos (hk : 3 ≤ k) (hl : 0 < l) : 0 < 1+signal k l := by
  linarith [(abs_le.mp (signal_bound hk hl)).1]

theorem intensity_one (d k l : ℕ) :
    intensity d k 1 l = (((d:ℝ)-1)*(k-1:ℝ))^l / (2*l) := by
  simp [intensity,traceMass,mul_pow]

theorem intensity_nn (hd : 2 ≤ d) (hk : 3 ≤ k) (l : ℕ) :
    0 ≤ intensity d k 1 l := by
  have ha : (1:ℝ) < d := by exact_mod_cast hd
  have hb : (3:ℝ) ≤ k := by exact_mod_cast hk
  have := sub_pos.mpr ha
  have : (0:ℝ) < k-1 := by linarith
  rw [intensity_one]
  positivity

theorem intensity_two (hk : 3 ≤ k) (d l : ℕ) :
    intensity d k 2 l = (1 + signal k l) * intensity d k 1 l := by
  have hb : (3:ℝ) ≤ k := by exact_mod_cast hk
  have : (0:ℝ) < k-1 := by linarith
  rw [intensity_one,signal,div_pow,mul_pow,intensity,traceMass]
  norm_num
  rw [← mul_div_assoc]
  congr 1
  field_simp

theorem intensity_sq (hk : 3 ≤ k) (d l : ℕ) :
    sqSignal k l * intensity d k 1 l =
    (1/2:ℝ)*((((d:ℝ)-1)/(k-1:ℝ))^l/l) := by
  have hb : (3:ℝ) ≤ k := by exact_mod_cast hk
  have : (0:ℝ) < k-1 := by linarith
  rw [intensity_one,sqSignal,signal,← pow_mul,Nat.mul_comm l, pow_mul,
    ← mul_div_assoc,← mul_pow]
  have h : ((-1:ℝ)/(k-1))^2 * ((d-1:ℝ)*(k-1:ℝ)) = ((d:ℝ)-1)/(k-1) := by
    field_simp
  rw [h]
  ring

def budget (d k L : ℕ) := exp (activity d k 1 L (sqSignal k))

theorem budget_limit (P : Params r s d) (sub : (d:ℝ) < critical r s) :
    Tendsto (budget d (r+s)) atTop (𝓝 (secondLimit r s d)) := by
  have hd : (1:ℝ) < d := (P.sizes sub).1
  have hk : (d:ℝ) < (↑(r+s:ℕ):ℝ) := by exact_mod_cast P.lt_k sub
  let z := ((d:ℝ)-1)/((↑(r+s:ℕ):ℝ)-1)
  have he : |z| < 1 := by
    unfold z
    rw [abs_of_pos (div_pos (by linarith) (by linarith)),div_lt_one (by linarith)]
    linarith
  have h := ((hasSum_pow_div_log_of_abs_lt_one he).mul_left (1/2:ℝ)).tendsto_sum_nat.rexp
  have heq : exp ((1/2:ℝ)*(-log (1-z))) = secondLimit r s d := by
    have hu : 0 < 1-z := by linarith [(abs_lt.mp he).2]
    rw [one_div,inv_mul_eq_div,exp_half,exp_neg,exp_log hu,secondLimit]
    congr 1
    rw [← inv_div,inv_inj]
    unfold z
    push_cast at *
    have : (0:ℝ) < r+s-1 := by linarith
    have : (0:ℝ) < r+s-d := by linarith
    field_simp
    ring
  rw [heq] at h
  refine h.congr fun L => ?_
  unfold budget activity
  congr 1
  exact sum_congr rfl fun j _ => by rw [intensity_sq P.hk,Nat.cast_succ]
end
end Occupy
