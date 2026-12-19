module

public import MultiView.MatrixBounds
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-!
The principal minor of an inverse and a log-determinant inequality.
These bounds compare the information of a cut to its own energy,
even if the correlation on the uncut pair is much stronger.
-/

namespace MultiView.Information
open MultiView.Gaussian Matrix Finset Real
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {C : Matrix J J ℝ}

/-- The complementary principal minor identity. Replace rows in the
chosen block by identity rows and multiply by the inverse. -/
theorem complementary (h : C.PosDef) (p : J → Prop) [DecidablePred p] :
    (C.toSquareBlockProp (fun i => ¬p i)).det / C.det =
    (C⁻¹.toSquareBlockProp p).det := by
  let X : Matrix J J ℝ := Matrix.of fun i j => if p i then (1 : Matrix J J ℝ) i j else C i j
  let Y : Matrix J J ℝ := Matrix.of fun i j => if p i then C⁻¹ i j else (1 : Matrix J J ℝ) i j
  have hinv := C.mul_nonsing_inv ((C.isUnit_iff_isUnit_det).mp h.isUnit)
  have hxy : X * C⁻¹ = Y := by
    ext i j
    by_cases hi : p i
    · simpa only [Matrix.mul_apply, X, Y, of_apply, ite_eq_left hi] using
        congrArg (fun Z : Matrix J J ℝ => Z i j) (one_mul C⁻¹)
    · simpa only [Matrix.mul_apply, X, Y, of_apply, ite_eq_right hi] using
        congrArg (fun Z : Matrix J J ℝ => Z i j) hinv
  have hx : X.det = (C.toSquareBlockProp (fun i => ¬p i)).det := by
    rw [X.twoBlockTriangular_det' p (by
      intro i hi j hj
      have hn : i ≠ j := by grind
      simp [X, hi, one_apply_ne hn])]
    have ha : X.toSquareBlockProp p = 1 := by
      ext i j
      simp [toSquareBlockProp, X, i.property]
      simp only [Matrix.one_apply, Subtype.ext_iff]
    have hb : X.toSquareBlockProp (fun i => ¬p i) = C.toSquareBlockProp (fun i => ¬p i) := by
      ext i j
      simp [toSquareBlockProp, X, i.property]
    rw [ha, hb, det_one, one_mul]
  have hy : Y.det = (C⁻¹.toSquareBlockProp p).det := by
    rw [Y.twoBlockTriangular_det p (by
      intro i hi j hj
      have hn : i ≠ j := by grind
      simp [Y, hi, one_apply_ne hn])]
    have ha : Y.toSquareBlockProp (fun i => ¬p i) = 1 := by
      ext i j
      simp [toSquareBlockProp, Y, i.property]
      simp only [Matrix.one_apply, Subtype.ext_iff]
    have hb : Y.toSquareBlockProp p = C⁻¹.toSquareBlockProp p := by
      ext i j
      simp [toSquareBlockProp, Y, i.property]
    rw [ha, hb, det_one, mul_one]
  rw [← hx, ← hy, ← hxy, det_mul, det_nonsing_inv, Ring.inverse_eq_inv, div_eq_mul_inv]

theorem log_det_bound (h : C.PosDef) :
    log C.det ≤ ∑ i, (C i i - 1) := by
  have te : ∑ i, C i i = C.trace := rfl
  rw [sum_sub_distrib, te, h.1.det_eq_prod_eigenvalues, h.1.trace_eq_sum_eigenvalues,
    ← sum_sub_distrib]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [log_prod (fun i _ => (h.eigenvalues_pos i).ne')]
  exact sum_le_sum fun i _ => log_le_sub_one_of_pos (h.eigenvalues_pos i)

/-- A bound on covariance minus the identity, in quadratic form. -/
def Small (C : Matrix J J ℝ) (h : ℝ) : Prop :=
  ∀ v : J → ℝ, |v ⬝ᵥ ((C-1) *ᵥ v)| ≤ h * (v ⬝ᵥ v)

theorem precision_upper (hc : C.PosDef) {h : ℝ} (hs : Small C h) (hh : h < 1) (x : J → ℝ) :
    (1-h) * (x ⬝ᵥ (C⁻¹ *ᵥ x)) ≤ x ⬝ᵥ x := by
  let y := C⁻¹ *ᵥ x
  have hxy : C *ᵥ y = x := by
    rw [show y = _ from rfl, mulVec_mulVec, C.mul_nonsing_inv
      ((C.isUnit_iff_isUnit_det).mp hc.isUnit), one_mulVec]
  have hlow : (1-h) * (y ⬝ᵥ y) ≤ x ⬝ᵥ y := by
    have ha := (abs_le.mp (hs y)).1
    rw [sub_mulVec, one_mulVec, hxy, dotProduct_sub, dotProduct_comm y x] at ha
    linarith
  have hn := self_nonneg (x - (1-h) • y)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, dotProduct_comm y x] at hn
  change (1-h) * (x ⬝ᵥ y) ≤ _
  simp only [smul_eq_mul] at hn
  linarith only [hn, mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hh.le)]


theorem precision_diagonal (hc : C.PosDef) {h : ℝ} (hs : Small C h) (hh : h < 1)
    (j : J) (hj : C j j = 1) :
    (1-h) * (C⁻¹ j j - 1) ≤ (C-1).col j ⬝ᵥ (C-1).col j := by
  let e : J → ℝ := Pi.single j (1:ℝ)
  have hC := C.mul_nonsing_inv ((C.isUnit_iff_isUnit_det).mp hc.isUnit)
  have hQ := C.nonsing_inv_mul ((C.isUnit_iff_isUnit_det).mp hc.isUnit)
  have hmul : C⁻¹ *ᵥ ((C-1) *ᵥ e) = e - C⁻¹ *ᵥ e := by
    rw [sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec, hQ, one_mulVec]
  have hcr : (C *ᵥ e) ⬝ᵥ (C⁻¹ *ᵥ e) = e ⬝ᵥ e := by
    have st : Cᵀ = C := by
      ext i k
      simpa using hc.1.apply i k
    rw [← vecMul_transpose, st, ← dotProduct_mulVec, mulVec_mulVec, hC, one_mulVec]
  have ha := precision_upper hc hs hh ((C-1) *ᵥ e)
  have eq : (C-1) *ᵥ e = (C-1).col j := by simp [e, Matrix.mulVec_single]
  conv_rhs at ha => rw [eq]
  rw [hmul, sub_mulVec, one_mulVec, sub_dotProduct, dotProduct_sub, hcr, dotProduct_sub] at ha
  simpa [e, Matrix.mulVec_single, single_dotProduct, dotProduct_single, hj, col,
    sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using ha

end
end MultiView.Information
