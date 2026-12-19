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
variable {ι : Type} [Fintype ι]

/-- Exact completion of the square in the matrix Brascamp--Lieb polar. -/
theorem square_trace (M B : Matrix ι ι ℝ) (hB : Bᵀ = B) :
    trace ((M + Mᵀ - B)ᵀ * (M + Mᵀ - B)) =
     2 * (trace (Mᵀ * M) + trace (M * M)) + trace (B*B) - 4*trace (Mᵀ*B) := by
  have he : trace (M * B) = trace (Mᵀ * B) := by
    simpa only [hB] using (trace_transpose_mul M B).symm
  have ht : trace (Mᵀ * Mᵀ) = trace (M * M) := trace_transpose_mul M M
  simp only [transpose_sub,transpose_add, transpose_transpose, hB, sub_mul, add_mul, mul_sub,
    mul_add, trace_sub, trace_add, ht, trace_mul_comm B M, trace_mul_comm B Mᵀ, he,
    trace_mul_comm M Mᵀ]
  ring

theorem sq_nonneg_trace (M : Matrix ι ι ℝ) : 0 ≤ trace (Mᵀ * M) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_conjTranspose_mul_self M).trace_nonneg

theorem polar (M B : Matrix ι ι ℝ) (hB : Bᵀ = B) :
    2 * trace (Mᵀ * B) - (trace (Mᵀ * M) + trace (M * M)) ≤ trace (B * B) / 2 := by
  linarith [sq_nonneg_trace (M + Mᵀ - B), square_trace M B hB]

open scoped MatrixOrder

variable [DecidableEq ι]

theorem gram {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    ∃ R : Matrix ι ι ℝ, Rᵀ * R = C := by
  refine ⟨CFC.sqrt C,?_⟩
  have hs : (CFC.sqrt C)ᵀ = CFC.sqrt C := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg C).posSemidef.isHermitian
  rw [hs, CFC.sqrt_mul_sqrt_self C hC.nonneg]

omit [DecidableEq ι] in
theorem gram_trace (R U V : Matrix ι ι ℝ) :
    trace ((R * U * Rᵀ)*(R * V * Rᵀ)) = trace (U*(Rᵀ*R)*V*(Rᵀ*R)) := by
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm R]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem gram_cross (R S U : Matrix ι ι ℝ) :
    trace ((R * U * Sᵀ)ᵀ*(R * U * Sᵀ)) = trace (Uᵀ*(Rᵀ*R)*U*(Sᵀ*S)) := by
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [trace_mul_comm S]
  simp only [Matrix.mul_assoc]

def curve (C D U : Matrix ι ι ℝ) : ℝ :=
    trace (Uᵀ*C*U*D) + trace (Uᵀ*C*U*C) + trace (U*C*U*C)

/-- The normalized precision term has the right sign even if singular. -/
theorem precision {C D : Matrix ι ι ℝ} (hC : C.PosSemidef) (hD : D.PosSemidef)
    (U : Matrix ι ι ℝ) : 0 ≤ trace (Uᵀ*C*U*D) := by
  obtain ⟨R,rfl⟩ := gram hC
  obtain ⟨S,rfl⟩ := gram hD
  rw [← gram_cross]; exact sq_nonneg_trace _

/-- The factor 1/2 is valid for every symmetric covariance direction,
    including an indefinite one, in arbitrary finite dimension. -/
theorem cov_polar {C D A : Matrix ι ι ℝ} (hC : C.PosSemidef) (hD : D.PosSemidef)
    (hA : Aᵀ = A) (U : Matrix ι ι ℝ) :
    2 * trace (Uᵀ*C*A*C) - curve C D U ≤ trace (A*C*A*C) / 2 := by
  have hd := precision hC hD U
  obtain ⟨R,rfl⟩ := gram hC
  have h := polar (R * U * Rᵀ) (R * A * Rᵀ)
    (by simp only [transpose_mul, transpose_transpose,hA,Matrix.mul_assoc])
  have ht : (R * U * Rᵀ)ᵀ = R * Uᵀ * Rᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [ht, gram_trace,gram_trace,gram_trace,gram_trace] at h
  unfold curve
  linarith only [hd,h]

theorem curve_nonneg {C D : Matrix ι ι ℝ} (hC : C.PosSemidef) (hD : D.PosSemidef)
    (U : Matrix ι ι ℝ) : 0 ≤ curve C D U := by
  have h := cov_polar (A := 0) hC hD (by simp) U
  simpa using h

end
end OddSpin.Vector

