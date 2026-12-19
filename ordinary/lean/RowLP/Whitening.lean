module

public import RowLP.Result

@[expose] public section

/-! Whitening from a raw population covariance. The same definitions
cover possibly different dimensions on the two sides of a pair. -/

namespace RowLP.Raw
open Matrix Finset MultiView.Many MultiView.Information
open scoped MatrixOrder
noncomputable section

variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    {A : Matrix D D ℝ} {B : Matrix E E ℝ}

def normalizer (A : Matrix D D ℝ) := (CFC.sqrt A)⁻¹

theorem normalizer_square (hA : A.PosDef) :
    (normalizer A)ᵀ * normalizer A = A⁻¹ := by
  rw [normalizer, transpose_nonsing_inv, root_symm, ← Matrix.mul_inv_rev,
    CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg]

theorem normalizer_unit (hA : A.PosDef) :
    normalizer A * CFC.sqrt A = 1 := by
  have h : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg
  have hu : IsUnit (CFC.sqrt A) :=
    isUnit_of_mul_isUnit_left (h.symm ▸ hA.isUnit : IsUnit (CFC.sqrt A * CFC.sqrt A))
  exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hu)

theorem identity_covariance (hA : A.PosDef) :
    normalizer A * A * (normalizer A)ᵀ = 1 := by
  have h : CFC.sqrt A * (CFC.sqrt A)ᵀ = A := by
    rw [root_symm, CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg]
  calc
    _ = normalizer A * (CFC.sqrt A * (CFC.sqrt A)ᵀ) * (normalizer A)ᵀ := by rw [h]
    _ = _ := by
      rw [← Matrix.mul_assoc, normalizer_unit hA, Matrix.one_mul, ← transpose_mul,
        normalizer_unit hA, transpose_one]

/-- Algebraic identity for the raw score with known within-view covariances. -/
theorem pair_score (hA : A.PosDef) (hB : B.PosDef) (R : Matrix D E ℝ)
    (x : D → ℝ) (y : E → ℝ) :
    (normalizer A *ᵥ x) ⬝ᵥ
        ((normalizer A * R * (normalizer B)ᵀ) *ᵥ (normalizer B *ᵥ y)) =
      x ⬝ᵥ ((A⁻¹ * R * B⁻¹) *ᵥ y) := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, normalizer_square hA,
    Matrix.mul_assoc, normalizer_square hB]

variable {V : Type*} [Fintype V] [LinearOrder V] {C : Joint V D}

def block (C : Joint V D) (u v : V) := C.submatrix (Prod.mk u) (Prod.mk v)
def marg (C : Joint V D) (v : V) := block C v v
def T (C : Joint V D) (v : V) := normalizer (marg C v)

omit [Fintype V] [LinearOrder V] [Fintype D] [DecidableEq D] in
theorem marg_pos (hC : C.PosDef) (v : V) : (marg C v).PosDef :=
  hC.submatrix (fun _ _ h => congrArg Prod.snd h)

def assemble (L : V → Matrix D D ℝ) : Joint V D :=
  Matrix.of fun i j => if i.1 = j.1 then L i.1 i.2 j.2 else 0

def changeBasis (C : Joint V D) := assemble (T C)
def normalized (C : Joint V D) := changeBasis C * C * (changeBasis C)ᵀ

omit [DecidableEq D] in
theorem block_left (L : V → Matrix D D ℝ) (C : Joint V D) (u v : V) :
    block (assemble L * C) u v = L u * block C u v := by
  ext i j
  simp only [block, submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem u (mem_univ _)]
  · simp [assemble]
  · intro a _ ha
    simp [assemble, Ne.symm ha]

omit [DecidableEq D] in
theorem block_right (L : V → Matrix D D ℝ) (C : Joint V D) (u v : V) :
    block (C * (assemble L)ᵀ) u v = block C u v * (L v)ᵀ := by
  ext i j
  simp only [block, submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem v (mem_univ _)]
  · simp [assemble]
  · intro a _ ha
    simp [assemble, Ne.symm ha]

theorem normalized_block (C : Joint V D) (u v : V) :
    block (normalized C) u v = T C u * block C u v * (T C v)ᵀ := by
  rw [normalized, changeBasis, block_right, block_left]

theorem normalized_white (hC : C.PosDef) : White (normalized C) := by
  intro v
  exact (normalized_block C v v).trans (identity_covariance (marg_pos hC v))

theorem basis_unit (hC : C.PosDef) : IsUnit (changeBasis C) := by
  let S := assemble fun v => CFC.sqrt (marg C v)
  have he : changeBasis C * S = 1 := by
    ext ⟨u,i⟩ ⟨v,j⟩
    change block (assemble (T C) * S) u v i j = _
    rw [block_left]
    by_cases h : u = v
    · subst v
      have hs : block S u u = CFC.sqrt (marg C u) := by ext; simp [S,assemble,block]
      rw [hs,T,normalizer_unit (marg_pos hC u)]
      simp [Matrix.one_apply]
    · have hs : block S u v = 0 := by ext; simp [S,assemble,block,h]
      simp [hs,h]
  exact isUnit_of_mul_isUnit_left (he.symm ▸ isUnit_one : IsUnit (changeBasis C * S))

theorem normalized_pos (hC : C.PosDef) : (normalized C).PosDef := by
  rw [normalized, ← conjTranspose_eq_transpose_of_trivial]
  exact hC.mul_mul_conjTranspose_same (vecMul_injective_iff_isUnit.mpr (basis_unit hC))

end
end RowLP.Raw
