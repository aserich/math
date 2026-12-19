module
public import MultiView.ManyCuts

@[expose] public section
namespace MultiView.Information
open MultiView.Gaussian Matrix Finset Real Filter Topology
open scoped MatrixOrder
noncomputable section
variable {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] {C : Matrix J J ℝ} {h : ℝ}

/-- The lower quadratic estimate on a precision matrix uses only the
upper bound on the covariance. Complete the square at C⁻¹ x. -/
theorem precision_lower (hc : C.PosDef) (hs : Small C h) (hh : 0 ≤ h) (x : J → ℝ) :
    x ⬝ᵥ x ≤ (1+h) * (x ⬝ᵥ (C⁻¹ *ᵥ x)) := by
  let y := C⁻¹ *ᵥ x
  have hxy : C *ᵥ y = x := by
    rw [show y = _ from rfl, mulVec_mulVec, C.mul_nonsing_inv
      ((C.isUnit_iff_isUnit_det).mp hc.isUnit), one_mulVec]
  have sym : Cᵀ = C := by rw [← conjTranspose_eq_transpose_of_trivial,hc.1.eq]
  have he : y ⬝ᵥ (C *ᵥ x) = x ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, sym, hxy]
  have hi := (abs_le.mp (hs x)).2
  rw [sub_mulVec, one_mulVec, dotProduct_sub] at hi
  have hq := hc.posSemidef.dotProduct_mulVec_nonneg ((1+h) • y - x)
  rw [star_trivial,mulVec_sub,mulVec_smul,hxy,sub_dotProduct,smul_dotProduct,
      dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,he,
      dotProduct_comm y x] at hq
  simp only [smul_eq_mul] at hq
  change _ ≤ (1+h) * (x ⬝ᵥ y)
  apply le_of_mul_le_mul_left _ (show 0 < 1+h by positivity)
  linarith only [hq,hi]

omit [DecidableEq J] in
theorem trace_lower (Y : Matrix K K ℝ) (B : Matrix K J ℝ) (l : ℝ)
    (hy : ∀ v, v ⬝ᵥ v ≤ l*(v ⬝ᵥ (Y *ᵥ v))) :
    frob B ≤ l * (Bᵀ * Y * B).trace := by
  rw [Matrix.mul_assoc]
  unfold frob
  rw [trace,mul_sum]
  exact sum_le_sum fun j _ => hy (fun i => B i j)

/-- Apply log det ≤ trace minus dimension to the reciprocal determinant.
This avoids any dimension-dependent Taylor remainder. -/
theorem reverse_schur [DecidableEq K] (A X : Matrix J J ℝ)
    (B : Matrix K J ℝ) (D : Matrix K K ℝ)
    (ha : A.PosDef) (hx : X.PosDef) (hd : D.PosDef)
    (sa : Small A h) (sd : Small D h) (hh : 0 ≤ h)
    (eq : A*X - 1 = Bᵀ * D⁻¹ * B * X) :
    frob B ≤ (1+h)^2 * log (A.det * X.det) := by
  have he : X⁻¹ = A - Bᵀ * D⁻¹ * B := by
    have hh' := congrArg (fun M => M * X⁻¹) eq
    rw [Matrix.sub_mul,Matrix.one_mul, Matrix.mul_assoc,Matrix.mul_assoc,
      X.mul_nonsing_inv ((X.isUnit_iff_isUnit_det).mp hx.isUnit),
      Matrix.mul_one,Matrix.mul_one] at hh'
    rw [← hh']
    abel
  have hl := log_product hx.inv ha.inv
  rw [det_nonsing_inv,det_nonsing_inv,Ring.inverse_eq_inv,Ring.inverse_eq_inv,
    ← _root_.mul_inv_rev,log_inv,he,Matrix.sub_mul,
    A.mul_nonsing_inv ((A.isUnit_iff_isUnit_det).mp ha.isUnit),
    trace_sub,trace_one] at hl
  have hlog : (Bᵀ * D⁻¹ * B * A⁻¹).trace ≤ log (A.det * X.det) := by linarith only [hl]
  let U := CFC.sqrt A⁻¹
  have hs : U * U = A⁻¹ := CFC.sqrt_mul_sqrt_self _ ha.inv.posSemidef.nonneg
  have ht : Uᵀ = U := root_symm _
  have h1 := trace_lower D⁻¹ (B*U) (1+h) (precision_lower hd sd hh)
  have heq : ((B*U)ᵀ * D⁻¹ * (B*U)).trace = (Bᵀ * D⁻¹ * B * A⁻¹).trace := by
    rw [transpose_mul, ht, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm U]
    simp only [Matrix.mul_assoc,hs]
  rw [heq] at h1
  have h2 := trace_lower A⁻¹ Bᵀ (1+h) (precision_lower ha sa hh)
  have hf : ((Bᵀ)ᵀ * A⁻¹ * Bᵀ).trace = frob (B*U) := by
    rw [transpose_transpose,← hs,← Matrix.mul_assoc B,Matrix.mul_assoc (B*U),
      trace_mul_comm,show U * Bᵀ = (B*U)ᵀ by rw [transpose_mul, ht]]
    rfl
  rw [hf, frob_transpose] at h2
  rw [pow_two, mul_assoc]
  exact h2.trans (mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul_of_nonneg_left hlog (by positivity))) (by positivity))


theorem reverse_cut (hc : C.PosDef) (hs : Small C h) (hh : 0 ≤ h)
    (p : J → Prop) [DecidablePred p] :
    frob (C.toBlock (fun j => ¬p j) p) ≤ 2*(1+h)^2 * logCut C p := by
  let q : J → Prop := fun j => ¬p j
  let A := C.toBlock p p
  let D := C.toBlock q q
  let B := C.toBlock q p
  let X := C⁻¹.toBlock p p
  let Y := C⁻¹.toBlock q p
  have ha : A.PosDef := hc.submatrix (e := fun i : Subtype p => i.val) Subtype.val_injective
  have hd : D.PosDef := hc.submatrix (e := fun i : Subtype q => i.val) Subtype.val_injective
  have hx : X.PosDef := hc.inv.submatrix (e := fun i : Subtype p => i.val) Subtype.val_injective
  have hbt : Bᵀ = C.toBlock p q := by
    ext i j
    simpa [B] using hc.1.apply i.val j.val
  have hi := C.mul_nonsing_inv ((C.isUnit_iff_isUnit_det).mp hc.isUnit)
  have htop : A*X + Bᵀ*Y = 1 := by
    rw [hbt, ← toBlock_mul_eq_add, hi, toBlock_one_self]
  have hbot : B*X + D*Y = 0 := by
    rw [← toBlock_mul_eq_add, hi]
    exact toBlock_one_disjoint (show Disjoint q p from fun f h₁ h₂ j h => h₁ j h (h₂ j h))
  have hy : D⁻¹ * B * X = -Y := by
    rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_left hbot, Matrix.mul_neg, ← Matrix.mul_assoc,
      D.nonsing_inv_mul ((D.isUnit_iff_isUnit_det).mp hd.isUnit), Matrix.one_mul]
  have hsch : A*X - 1 = Bᵀ * D⁻¹ * B * X := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc D⁻¹ B, hy, Matrix.mul_neg]
    rw [sub_eq_iff_eq_add, ← htop]
    abel
  have hres := reverse_schur A X B D ha hx hd (small_block hs p) (small_block hs q) hh hsch
  have he : (C.toBlock q q).det / C.det = X.det := complementary hc p
  unfold logCut
  rw [mul_div_assoc, he]
  change frob B ≤ 2*(1+h)^2*(log (A.det * X.det)/2)
  linarith only [hres]

end
end MultiView.Information
