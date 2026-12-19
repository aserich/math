module

public import OddSpin.Nakano
public import OddSpin.Counts

@[expose] public section

open Matrix
namespace OddSpin.Vector
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Divide through by the Gaussian density. The r parameters are its log gradient.
    The extra D term is minus its log Hessian. -/
def weighted (x r : ι → ℝ) (D : Matrix ι ι ℝ) (j i : ι) : Matrix ι ι ℝ :=
  let p := prob x
  let C := cov p
  let first := fun k => changeCov p k + r k • C
  let next := second p j i + r i • changeCov p j + r j • changeCov p i +
        (r j*r i - D j i) • C
  first j * C⁻¹ * first i - next

theorem cancel_density (x r : ι → ℝ) (D : Matrix ι ι ℝ) (j i : ι) :
    weighted x r D j i = normalized x D j i := by
  let C := cov (prob x)
  have hc : IsUnit C.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (logit_posDef x).isUnit
  have h1 : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hc
  have h2 : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hc
  let F := changeCov (prob x)
  have h3 : F j * C⁻¹ * C = F j := by rw [Matrix.mul_assoc, h2,Matrix.mul_one]
  change ((F j + r j • C)*C⁻¹*(F i+r i • C)) -
    (second (prob x) j i + r i • F j + r j • F i + (r j*r i-D j i) • C)
      = tensor C D j i + (F j*C⁻¹*F i-second (prob x) j i)
  rw [add_mul,smul_mul_assoc,h1,add_mul,mul_add,mul_smul_comm,h3,smul_mul_assoc,
    Matrix.one_mul]
  ext a b
  simp only [tensor,Matrix.of_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem weighted_nakano (x r : ι → ℝ) {D : Matrix ι ι ℝ} (hD : D.PosSemidef)
    (U : Matrix ι ι ℝ) : 0 ≤ contract (weighted x r D) U := by
  rw [show weighted x r D = normalized x D from funext (fun j => funext (cancel_density x r D j))]
  exact nakano x hD U

theorem weighted_half (x r : ι → ℝ) {D A : Matrix ι ι ℝ} (hD : D.PosSemidef)
    (hA : Aᵀ = A) (U : Matrix ι ι ℝ) :
    let C := cov (prob x)
    2 * trace (Uᵀ*C*A*C) - contract (weighted x r D) U ≤ trace (A*C*A*C)/2 := by
  rw [show weighted x r D = normalized x D from funext (fun j => funext (cancel_density x r D j))]
  exact half_bound x hD hA U

/-- Derivatives of the test used in matrix Brascamp--Lieb. -/
theorem observable_deriv (x : ι → ℝ) (A : Matrix ι ι ℝ) (j a : ι) :
    HasDerivAt (fun t => (A *ᵥ prob (shift x j t)) a)
      ((A*cov (prob x)) a j) 0 :=
  HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (logit_deriv x j i).const_mul (A a i))

open MeasureTheory

def matrixPolar (x r : ι → ℝ) (D A : Matrix ι ι ℝ) : ℝ :=
  ⨆ U : Matrix ι ι ℝ, 2 * trace (Uᵀ * cov (prob x) * A * cov (prob x))
                         - contract (weighted x r D) U

theorem pointwise_polar (x r : ι → ℝ) {D A : Matrix ι ι ℝ} (hD : D.PosSemidef)
    (hA : Aᵀ = A) :
    0 ≤ matrixPolar x r D A ∧
    matrixPolar x r D A ≤ trace (A * cov (prob x) * A * cov (prob x))/2 := by
  let f := fun U : Matrix ι ι ℝ => 2 * trace (Uᵀ * cov (prob x) * A * cov (prob x))
                         - contract (weighted x r D) U
  have hb : ∀ U, f U ≤ trace (A * cov (prob x) * A * cov (prob x))/2 :=
    weighted_half x r hD hA
  have hz : f 0 = 0 := by simp [f, contract]
  refine ⟨?_,ciSup_le hb⟩
  have hh : BddAbove (Set.range f) := ⟨_,Set.forall_mem_range.mpr hb⟩
  exact hz.symm.le.trans (le_ciSup hh 0)

/-- Use the actual integral. The analytic input is the variance comparison
    hBL and integrability of the bounded continuous trace term. -/
theorem variance_bound {D A : Matrix ι ι ℝ} (hD : D.PosSemidef)
    (hA : Aᵀ = A) (r : (ι → ℝ) → ι → ℝ) (μ : Measure (ι → ℝ))
    (hi : Integrable (fun x => trace (A * cov (prob x) * A * cov (prob x))) μ)
    {V : ℝ} (hBL : V ≤ ∫ x, matrixPolar x (r x) D A ∂μ) :
    V - (∫ x, trace (A * cov (prob x) * A * cov (prob x)) ∂μ) / 2 ≤ 0 := by
  rw [sub_nonpos, ← integral_div]
  refine hBL.trans (integral_mono_of_nonneg ?_ (hi.div_const 2) ?_)
  · exact Filter.Eventually.of_forall fun x => (pointwise_polar x (r x) hD hA).1
  · exact Filter.Eventually.of_forall fun x => (pointwise_polar x (r x) hD hA).2

end
end OddSpin.Vector

