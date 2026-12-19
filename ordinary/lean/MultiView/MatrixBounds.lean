module

public import MultiView.Gaussian

@[expose] public section

/-! Matrix estimates used to bound quadratic tests after a covariance factor. -/

namespace MultiView.Gaussian
open Matrix Finset
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

theorem self_nonneg (x : I → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

def frob (A : Matrix I J ℝ) : ℝ :=
  ∑ j, (fun i => A i j) ⬝ᵥ (fun i => A i j)

theorem frob_nonneg (A : Matrix I J ℝ) : 0 ≤ frob A :=
  sum_nonneg fun _ _ => self_nonneg _

theorem frob_transpose (A : Matrix I J ℝ) : frob Aᵀ = frob A := by
  simp only [frob, dotProduct, transpose_apply]
  rw [sum_comm]

theorem trace_frob {A : Matrix I I ℝ} (sym : Aᵀ = A) :
    (A*A).trace = frob A := by
  simp only [trace, diag_apply, frob, dotProduct]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change A i j * A j i = A j i * A j i
  rw [show A j i = A i j from congrArg (fun N : Matrix I I ℝ => N i j) sym]

def Upper (G : Matrix I J ℝ) (C : ℝ) : Prop :=
  ∀ x : J → ℝ, (G *ᵥ x) ⬝ᵥ (G *ᵥ x) ≤ C * (x ⬝ᵥ x)

theorem Upper.transpose {G : Matrix I J ℝ} {C : ℝ} (h : Upper G C) (hc : 0 < C) :
    Upper Gᵀ C := by
  intro x
  let y := Gᵀ *ᵥ x
  have hy : (G *ᵥ y) ⬝ᵥ x = y ⬝ᵥ y := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose]
  have rev : x ⬝ᵥ (G *ᵥ y) = y ⬝ᵥ y := by rw [dotProduct_comm, hy]
  have hsq := self_nonneg (G *ᵥ y - C • x)
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    hy, rev] at hsq
  change y ⬝ᵥ y ≤ _
  apply le_of_mul_le_mul_left _ hc
  linarith [h y]

theorem Upper.frob_mul {G : Matrix I J ℝ} {C : ℝ} (h : Upper G C) (B : Matrix J K ℝ) :
    frob (G*B) ≤ C * frob B := by
  unfold frob
  rw [Finset.mul_sum]
  exact sum_le_sum fun k _ => h (fun j => B j k)

theorem Upper.frob_both {G : Matrix I J ℝ} {C : ℝ} (h : Upper G C) (hc : 0 < C)
    (N : Matrix I I ℝ) : frob (Gᵀ * N * G) ≤ C^2 * frob N := by
  have h' := h.transpose hc
  rw [Matrix.mul_assoc, pow_two, mul_assoc]
  refine (h'.frob_mul _).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  rw [← frob_transpose (N*G), transpose_mul, ← frob_transpose N]
  exact h'.frob_mul _

theorem quad_change (G : Matrix I J ℝ) (N : Matrix I I ℝ) (x : J → ℝ) :
    x ⬝ᵥ ((Gᵀ * N * G) *ᵥ x) = (G *ᵥ x) ⬝ᵥ (N *ᵥ (G *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

omit [Fintype J] in
theorem sym_change (G : Matrix I J ℝ) {N : Matrix I I ℝ} (h : Nᵀ = N) :
    (Gᵀ * N * G)ᵀ = Gᵀ * N * G := by
  rw [transpose_mul, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]

theorem eigen_bound [DecidableEq I] {A : Matrix I I ℝ} {δ : ℝ}
    (h : A.IsHermitian) (bound : ∀ x : I → ℝ, |x ⬝ᵥ (A *ᵥ x)| ≤ δ * (x ⬝ᵥ x))
    (i : I) : |h.eigenvalues i| ≤ δ := by
  let x := (h.eigenvectorBasis i).ofLp
  have unit : x ⬝ᵥ x = 1 := by
    have he := EuclideanSpace.real_norm_sq_eq (h.eigenvectorBasis i)
    rw [OrthonormalBasis.norm_eq_one, one_pow] at he
    simpa [dotProduct, pow_two, x] using he.symm
  have hb := bound x
  rw [show A *ᵥ x = h.eigenvalues i • x from h.mulVec_eigenvectorBasis i,
    dotProduct_smul, smul_eq_mul, unit, mul_one, mul_one] at hb
  exact hb

end
end MultiView.Gaussian
