module

public import OddSpin.Softmax
public import OddSpin.Polar

@[expose] public section

open Matrix
namespace OddSpin.Vector
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Right logarithmic derivative of the categorical Hessian. -/
def rate (p : ι → ℝ) (j : ι) : Matrix ι ι ℝ := Matrix.of fun a b =>
  (if b = j then (if a = j then (1:ℝ) else 0) - p a else 0) -
    (if b = a then p j else 0)

def changeCov (p : ι → ℝ) (j : ι) := rate p j * cov p

theorem rate_mul (p : ι → ℝ) (j : ι) (V : Matrix ι ι ℝ) (a b : ι) :
    (rate p j * V) a b =
       ((if a = j then (1:ℝ) else 0) - p a) * V j b - p j * V a b := by
  simp only [Matrix.mul_apply,rate,of_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem changeCov_entry (p : ι → ℝ) (j a b : ι) :
    changeCov p j a b =
      (if a = b then cov p a j else 0) -
         (cov p a j * p b + p a * cov p b j) := by
  unfold changeCov
  rw [rate_mul]
  by_cases ha : a = b
  · subst b
    by_cases hj : a = j
    · subst j; simp only [cov_entry,ite_true]; ring
    · simp only [cov_entry, hj, Ne.symm hj, ite_true, ite_false]; ring
  · by_cases hj : a = j
    · subst j
      simp only [cov_entry, ha, Ne.symm ha,ite_true, ite_false]; ring
    · by_cases hb : b = j
      · subst j; simp only [cov_entry,ha,ite_true,ite_false]; ring
      · simp only [cov_entry,ha,hj,hb,Ne.symm hb,ite_false]; ring

theorem covariance_deriv (x : ι → ℝ) (j a b : ι) :
    HasDerivAt (fun t => cov (prob (shift x j t)) a b) (changeCov (prob x) j a b) 0 := by
  simp only [changeCov_entry, cov_entry]
  have hd := logit_deriv x j a
  have he := logit_deriv x j b
  simp only [cov_entry] at hd he
  have hm := hd.mul he
  simp only [shift_zero] at hm
  by_cases h : a = b
  · simp only [h,ite_true] at hd hm ⊢
    exact hd.sub hm
  · simp only [h,ite_false]
    exact (hasDerivAt_const (0:ℝ) (0:ℝ)).sub hm

/-- The order i,j in the rank-one term is essential. -/
def block (C : Matrix ι ι ℝ) (j i : ι) : Matrix ι ι ℝ :=
  Matrix.of fun a b => C j i * C a b + C a i * C j b

def second (p : ι → ℝ) (j i : ι) :=
  rate p j * changeCov p i - block (cov p) j i

theorem covariance_second (x : ι → ℝ) (j i a b : ι) :
    HasDerivAt (fun t => changeCov (prob (shift x i t)) j a b)
      (second (prob x) j i a b) 0 := by
  have h := ((logit_deriv x i a).const_sub (if a = j then (1:ℝ) else 0)).mul
    (covariance_deriv x i j b)
  have k := (logit_deriv x i j).mul (covariance_deriv x i a b)
  simp only [shift_zero] at h k
  simp only [changeCov,rate_mul]
  change HasDerivAt _ (second (prob x) j i a b) 0
  convert h.sub k using 1
  · unfold second
    rw [Matrix.sub_apply,rate_mul]
    simp only [block,of_apply]
    ring

theorem curvature_entry (x : ι → ℝ) (j i : ι) :
    let p := prob x
    changeCov p j * (cov p)⁻¹ * changeCov p i - second p j i =
      block (cov p) j i := by
  dsimp only
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (logit_posDef x).isUnit
  have he : changeCov (prob x) j * (cov (prob x))⁻¹ = rate (prob x) j := by
    rw [changeCov,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one]
  rw [he,second,sub_sub_cancel]

/-- Multiplying C by a scalar weight with a prescribed log-Hessian.
    This is the cancellation of all mixed first-derivative terms. -/
theorem density_cancellation (ρ r s d X Y Z V : ℝ) :
    ρ * (X+r*Y+s*Z+r*s*V) - ρ*(Y*r + Z*s + (r*s-d)*V) = ρ * (X+d*V) := by
  ring

end
end OddSpin.Vector

