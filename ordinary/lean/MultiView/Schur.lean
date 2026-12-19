module

public import MultiView.Precision
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-!
The information of any Gaussian cut, expressed by a ratio of
determinants, is controlled by the Frobenius energy across that cut.
No dimension-dependent error term appears in this estimate.
-/

namespace MultiView.Information
open MultiView.Gaussian Matrix Finset Real
open scoped MatrixOrder
noncomputable section

variable {J K : Type*} [Fintype J] [Fintype K]

def extend (p : J → Prop) [DecidablePred p] (v : Subtype p → ℝ) : J → ℝ :=
  fun i => if h : p i then v ⟨i,h⟩ else 0

theorem extend_dot (p : J → Prop) [DecidablePred p] (v : Subtype p → ℝ) (y : J → ℝ) :
    extend p v ⬝ᵥ y = v ⬝ᵥ (fun i => y i.val) := by
  rw [dotProduct, ← Fintype.sum_subtype_add_sum_subtype p]
  have he : ∑ i : {j // ¬p j}, extend p v i.val * y i.val = 0 :=
    sum_eq_zero fun i _ => by simp [extend, i.property]
  rw [he, add_zero]
  exact sum_congr rfl fun i _ => by simp [extend, i.property]

theorem extend_self (p : J → Prop) [DecidablePred p] (v : Subtype p → ℝ) :
    extend p v ⬝ᵥ extend p v = v ⬝ᵥ v := by
  rw [extend_dot]
  exact sum_congr rfl fun i _ => by simp [extend,i.property]

theorem extend_eval (p : J → Prop) [DecidablePred p] (v : Subtype p → ℝ) (C : Matrix J J ℝ) :
    extend p v ⬝ᵥ (C *ᵥ extend p v) = v ⬝ᵥ (C.toBlock p p *ᵥ v) := by
  rw [extend_dot]
  apply congrArg (fun x => v ⬝ᵥ x)
  ext i
  change (fun j => C i.val j) ⬝ᵥ extend p v = _
  rw [dotProduct_comm, extend_dot, dotProduct_comm]
  rfl

variable [DecidableEq J] {C : Matrix J J ℝ} {h : ℝ}

theorem small_block (hs : Small C h) (p : J → Prop) [DecidablePred p] :
    Small (C.toBlock p p) h := by
  intro v
  have hh := hs (extend p v)
  rw [sub_mulVec, one_mulVec, dotProduct_sub, extend_eval, extend_self] at hh
  rw [sub_mulVec, one_mulVec, dotProduct_sub]
  exact hh

theorem precision_block (hc : C.PosDef) (hs : Small C h) (hh : h < 1)
    (p : J → Prop) [DecidablePred p] (v : Subtype p → ℝ) :
    (1-h)*(v ⬝ᵥ (C⁻¹.toBlock p p *ᵥ v)) ≤ v ⬝ᵥ v := by
  have hb := precision_upper hc hs hh (extend p v)
  rwa [extend_self, extend_eval] at hb

theorem root_symm (X : Matrix J J ℝ) : (CFC.sqrt X)ᵀ = CFC.sqrt X := by
  have hs : (CFC.sqrt X).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)
  rw [← conjTranspose_eq_transpose_of_trivial, hs.1.eq]

theorem log_product {A X : Matrix J J ℝ} (ha : A.PosDef) (hx : X.PosDef) :
    log (A.det * X.det) ≤ (A*X).trace - Fintype.card J := by
  let U := CFC.sqrt X
  have hs : U * U = X := CFC.sqrt_mul_sqrt_self X hx.posSemidef.nonneg
  have hu : IsUnit U := isUnit_of_mul_isUnit_left (hs.symm ▸ hx.isUnit : IsUnit (U*U))
  have hpos : (U*A*U).PosDef := by
    have hh := ha.mul_mul_conjTranspose_same (vecMul_injective_iff_isUnit.mpr hu)
    rwa [conjTranspose_eq_transpose_of_trivial, root_symm] at hh
  have hlog := log_det_bound hpos
  have t : (U*A*U).trace = (A*X).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hs]
  have d : (U*A*U).det = A.det * X.det := by
    rw [det_mul,det_mul,← hs,det_mul]
    ring
  rw [d, sum_sub_distrib, show ∑ i, (U*A*U) i i = (U*A*U).trace from rfl,
    t,sum_const,card_univ,nsmul_eq_mul,mul_one] at hlog
  exact hlog


omit [DecidableEq J] in
/-- Trace against a positive quadratic bound, summed over columns. -/
theorem trace_bound (Y : Matrix K K ℝ) (B : Matrix K J ℝ) (l : ℝ)
    (hu : ∀ v, l*(v ⬝ᵥ (Y *ᵥ v)) ≤ v ⬝ᵥ v) :
    l * (Bᵀ * Y * B).trace ≤ frob B := by
  rw [Matrix.mul_assoc]
  unfold frob
  rw [trace, mul_sum]
  apply sum_le_sum
  intro j _
  exact hu (fun i => B i j)

theorem schur_energy (A X : Matrix J J ℝ) (B : Matrix K J ℝ) (Y : Matrix K K ℝ)
    (ha : A.PosDef) (hx : X.PosDef) (l : ℝ) (hl : 0 < l)
    (hu : ∀ v, l*(v ⬝ᵥ (X *ᵥ v)) ≤ v ⬝ᵥ v)
    (hy : ∀ v, l*(v ⬝ᵥ (Y *ᵥ v)) ≤ v ⬝ᵥ v)
    (eq : A*X - 1 = Bᵀ * Y * B * X) :
    l^2 * log (A.det * X.det) ≤ frob B := by
  let U := CFC.sqrt X
  have hs : U * U = X := CFC.sqrt_mul_sqrt_self X hx.posSemidef.nonneg
  have ht : Uᵀ = U := root_symm _
  have he : ((B*U)ᵀ * Y * (B*U)).trace = (A*X).trace - Fintype.card J := by
    rw [← trace_one (n := J) (R := ℝ), ← trace_sub, eq, transpose_mul, ht]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm U]
    simp only [Matrix.mul_assoc, hs]
  have h1 := trace_bound Y (B*U) l hy
  rw [he] at h1
  have h2 := trace_bound X Bᵀ l hu
  have hf : ((Bᵀ)ᵀ * X * Bᵀ).trace = frob (B*U) := by
    rw [transpose_transpose, ← hs, ← Matrix.mul_assoc B, Matrix.mul_assoc (B*U),
      trace_mul_comm, show U * Bᵀ = (B*U)ᵀ by rw [transpose_mul, ht]]
    rfl
  rw [hf, frob_transpose] at h2
  rw [pow_two, mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (log_product ha hx) hl.le).trans h1) hl.le).trans h2


/-- Gaussian information between the coordinates selected by p and the rest. -/
def logCut (C : Matrix J J ℝ) (p : J → Prop) [DecidablePred p] : ℝ :=
  log ((C.toBlock p p).det * (C.toBlock (fun j => ¬p j) (fun j => ¬p j)).det / C.det) / 2

theorem cut_energy (hc : C.PosDef) (hs : Small C h) (hh : h < 1)
    (p : J → Prop) [DecidablePred p] :
    2*(1-h)^2 * logCut C p ≤ frob (C.toBlock (fun j => ¬p j) p) := by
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
  have hres := schur_energy A X B D⁻¹ ha hx (1-h) (by linarith)
    (precision_block hc hs hh p) (precision_upper hd (small_block hs q) hh) hsch
  have he : (C.toBlock q q).det / C.det = X.det := complementary hc p
  unfold logCut
  rw [mul_div_assoc, he]
  change 2*(1-h)^2*(log (A.det * X.det)/2) ≤ frob B
  linarith only [hres]

end
end MultiView.Information
