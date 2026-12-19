module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

open Matrix
namespace OddSpin.Vector
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The state with fixed logit zero is outside the index type. -/
def normZ (x : ι → ℝ) : ℝ := 1 + ∑ i, Real.exp (x i)

def prob (x : ι → ℝ) (i : ι) : ℝ := Real.exp (x i) / normZ x

def cov (p : ι → ℝ) : Matrix ι ι ℝ := diagonal p - vecMulVec p p

omit [Fintype ι] in
theorem cov_entry (p : ι → ℝ) (a b : ι) :
    cov p a b = (if a = b then p a else 0) - p a * p b := by
  simp [cov, diagonal_apply, vecMulVec_apply]

omit [Fintype ι] in
theorem cov_symm (p : ι → ℝ) : (cov p)ᵀ = cov p := by
  ext a b
  simp only [transpose_apply, cov_entry]
  by_cases hab : a = b
  · subst b; rfl
  · simp [hab, Ne.symm hab, mul_comm]

omit [DecidableEq ι] in
theorem normZ_pos (x : ι → ℝ) : 0 < normZ x := by unfold normZ; positivity

omit [DecidableEq ι] in
theorem prob_pos (x : ι → ℝ) (i : ι) : 0 < prob x i :=
  div_pos (Real.exp_pos _) (normZ_pos _)

omit [DecidableEq ι] in
theorem prob_sum (x : ι → ℝ) : ∑ i, prob x i < 1 := by
  unfold prob
  rw [← Finset.sum_div, div_lt_one (normZ_pos _)]
  unfold normZ
  linarith

theorem cov_variance (p y : ι → ℝ) :
    star y ⬝ᵥ cov p *ᵥ y =
       (1 - ∑ i, p i) * (p ⬝ᵥ y)^2 + ∑ i, p i * (y i - p ⬝ᵥ y)^2 := by
  have he (i : ι) : (cov p *ᵥ y) i = p i * y i - (p ⬝ᵥ y) * p i := by
    simp only [cov, sub_mulVec, vecMulVec_mulVec, Pi.sub_apply, mulVec_diagonal,
      Pi.smul_apply]
    change p i * y i - p i * (p ⬝ᵥ y) = _
    ring
  have hs : star y = y := by ext; simp
  rw [hs]
  calc
    _ = ∑ i, (p i * (y i - p ⬝ᵥ y)^2 + (p ⬝ᵥ y) * (p i * y i)
                 - (p ⬝ᵥ y)^2 * p i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [he]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change _ + (p ⬝ᵥ y) * (p ⬝ᵥ y) - _ = _
      ring

theorem cov_posDef {p : ι → ℝ} (hp : ∀ i, 0 < p i) (hs : ∑ i, p i < 1) :
    (cov p).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, cov_symm]
  intro y hy
  rw [cov_variance]
  have h : 0 < 1 - ∑ i, p i := sub_pos.mpr hs
  by_cases h0 : p ⬝ᵥ y = 0
  · simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_add, sub_zero]
    obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra! h
      exact hy (funext h)
    apply Finset.sum_pos'
    · exact fun a _ => mul_nonneg (hp a).le (sq_nonneg _)
    · exact ⟨i, Finset.mem_univ _, mul_pos (hp _) (sq_pos_of_ne_zero hi)⟩
  · exact add_pos_of_pos_of_nonneg (mul_pos h (sq_pos_of_ne_zero h0))
      (Finset.sum_nonneg fun a _ => mul_nonneg (hp a).le (sq_nonneg _))

theorem logit_posDef (x : ι → ℝ) : (cov (prob x)).PosDef :=
  cov_posDef (prob_pos _) (prob_sum _)

def shift (x : ι → ℝ) (j : ι) (t : ℝ) (i : ι) : ℝ :=
  x i + t * (if i = j then 1 else 0)

omit [Fintype ι] in
@[simp] theorem shift_zero (x : ι → ℝ) (j : ι) : shift x j 0 = x := by
  ext i; simp [shift]

omit [Fintype ι] in
theorem logit_exp (x : ι → ℝ) (j i : ι) :
    HasDerivAt (fun t => Real.exp (shift x j t i))
      (if i = j then Real.exp (x i) else 0) 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).mul_const (if i = j then (1:ℝ) else 0)).const_add
    (x i)).exp
  by_cases h' : i = j <;> simpa [shift,h'] using h

theorem logit_norm (x : ι → ℝ) (j : ι) :
    HasDerivAt (fun t => normZ (shift x j t)) (Real.exp (x j)) 0 := by
  have h := (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => logit_exp x j i)).const_add 1
  simpa only [normZ, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

theorem logit_deriv (x : ι → ℝ) (j a : ι) :
    HasDerivAt (fun t => prob (shift x j t) a) (cov (prob x) a j) 0 := by
  have h := (logit_exp x j a).div (logit_norm x j)
    (by simpa using (normZ_pos x).ne')
  simp only [shift_zero] at h
  convert h using 1
  · rfl
  rw [cov_entry]
  have hZ := (normZ_pos x).ne'
  by_cases eq : a = j <;> simp only [prob,eq,ite_true,ite_false] <;> field_simp; ring

end
end OddSpin.Vector

