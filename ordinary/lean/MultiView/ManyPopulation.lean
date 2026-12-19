module

public import MultiView.Precision
public import MultiView.ManyShuffle
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-! One independent Gaussian vector per object, generated from the
positive square root of an arbitrary population covariance. -/

namespace MultiView.Many
open MultiView.Gaussian MultiView.Information Matrix Finset Real
open scoped MatrixOrder
noncomputable section

variable {V I D : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

abbrev Joint (V D : Type*) := Matrix (V × D) (V × D) ℝ

def pairs (C : Joint V D) (p : Edge V) := C.submatrix (Prod.mk p.val.1) (Prod.mk p.val.2)

def White (C : Joint V D) : Prop := ∀ v : V, C.submatrix (Prod.mk v) (Prod.mk v) = 1

abbrev Input (V I D : Type*) := I × (V × D)

def synth (I : Type*) [DecidableEq I] (C : Joint V D) : Matrix (Coord V I D) (Input V I D) ℝ :=
  Matrix.of fun t z => if t.1.2 = z.1 then CFC.sqrt C (t.1.1, t.2) z.2 else 0

variable {C : Joint V D}

theorem root_square (hc : C.PosDef) :
    CFC.sqrt C * (CFC.sqrt C)ᵀ = C := by
  have hs : (CFC.sqrt C).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)
  rw [← conjTranspose_eq_transpose_of_trivial, hs.1.eq]
  exact CFC.sqrt_mul_sqrt_self _ hc.posSemidef.nonneg

theorem gram (hc : C.PosDef) (a b : V) (i j : I) (d e : D) :
    (synth I C * (synth I C)ᵀ) ((a,i), d) ((b,j), e) =
      if i = j then C (a,d) (b,e) else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single_of_mem i (mem_univ _)]
  · by_cases hi : i = j
    · subst j
      simpa [synth, Matrix.mul_apply] using
        congrArg (fun Z : Joint V D => Z (a,d) (b,e)) (root_square hc)
    · simp [synth, hi, Ne.symm hi]
  · intro j _ he
    simp [synth, Ne.symm he]

theorem cross (hc : C.PosDef) : Cross (synth I C) (pairs C) := by
  rintro ⟨a,i,j⟩ d e
  exact gram hc a.val.1 a.val.2 i j d e

omit [DecidableEq I] [DecidableEq D] [LinearOrder V] in
theorem sum_rows (f : Coord V I D → ℝ) :
    ∑ t, f t = ∑ i : I, ∑ z : V × D, f ((z.1,i),z.2) := by
  let e : Input V I D ≃ Coord V I D :=
    { toFun := fun z => ((z.2.1,z.1),z.2.2)
      invFun := fun t => (t.1.2,t.1.1,t.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rfl

def slice (v : Coord V I D → ℝ) (i : I) (z : V × D) : ℝ := v ((z.1,i), z.2)

theorem eval_row (hc : C.PosDef) (v : Coord V I D → ℝ) (i : I) (z : V × D) :
    ((synth I C * (synth I C)ᵀ) *ᵥ v) ((z.1,i),z.2) = (C *ᵥ slice v i) z := by
  simp only [Matrix.mulVec, dotProduct, sum_rows, gram hc]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [slice]
  · intro j _ he
    simp [Ne.symm he]

theorem close (hc : C.PosDef) {h : ℝ} (hs : Small C h) : Close (synth I C) h := by
  intro v
  have he : v ⬝ᵥ ((synth I C * (synth I C)ᵀ - 1) *ᵥ v) =
      ∑ i : I, slice v i ⬝ᵥ ((C-1) *ᵥ slice v i) := by
    simp only [sub_mulVec, one_mulVec, dotProduct, Pi.sub_apply, sum_rows, eval_row hc, slice]
  have hv : v ⬝ᵥ v = ∑ i : I, slice v i ⬝ᵥ slice v i := by simp only [dotProduct, sum_rows, slice]
  rw [he, hv, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hs (slice v i))

end
end MultiView.Many
