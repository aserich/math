module

public import RowLP.CutInvariant

@[expose] public section

/-! Apply the whitening map to each row of the actual raw sample.
The Gaussian source used on the two sides is identical. -/

namespace RowLP.Raw
open MultiView.Many MultiView.Information Matrix Finset
open scoped MatrixOrder
noncomputable section

variable {V I D : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]
    [Fintype D] [DecidableEq D] {C : Joint V D}

/-- Pair coefficients acting on the displayed rows before whitening. -/
def coefficients (C : Joint V D) (p : Edge V) :=
  (marg C p.val.1)⁻¹ * pairs C p * (marg C p.val.2)⁻¹

def standardize (C : Joint V D) (Y : Coord V I D → ℝ) (t : Coord V I D) :=
  (T C t.1.1 *ᵥ row Y t.1) t.2

omit [Fintype I] [DecidableEq I] in
theorem same_objective (hc : C.PosDef) (Y : Coord V I D → ℝ) :
    linear (pairs (normalized C)) (standardize C Y) = linear (coefficients C) Y := by
  funext e
  rw [linear_formula, linear_formula]
  apply sum_congr rfl
  intro p _
  let u := p.val.1
  let v := p.val.2
  change (T C u *ᵥ row Y (u,e u)) ⬝ᵥ
    (block (normalized C) u v *ᵥ (T C v *ᵥ row Y (v,e v))) = _
  rw [normalized_block]
  exact pair_score (marg_pos hc u) (marg_pos hc v) _ _ _

omit [Fintype I] [DecidableEq I] [Fintype V] [LinearOrder V] in
theorem standardize_display (σ : Orders V I) (C : Joint V D) (Y : Coord V I D → ℝ) :
    standardize C (display σ Y) = display σ (standardize C Y) := rfl

def generation (I : Type*) [DecidableEq I] (C : Joint V D) :
    Matrix (Coord V I D) (Input V I D) ℝ :=
  Matrix.of fun t z => if t.1.2 = z.1 then
    (changeBasis C * CFC.sqrt C) (t.1.1,t.2) z.2 else 0

theorem draw_eq (C : Joint V D) (x : Input V I D → ℝ) :
    generation I C *ᵥ x = standardize C (synth I C *ᵥ x) := by
  funext t
  rcases t with ⟨⟨v,i⟩,d⟩
  let y : V × D → ℝ := fun z => x (i,z)
  have h (L : Joint V D) :
      ∑ z : Input V I D, (if i = z.1 then L (v,d) z.2 else 0) * x z = (L *ᵥ y) (v,d) := by
    rw [Fintype.sum_prod_type,sum_eq_single_of_mem i (mem_univ _)]
    · simp [mulVec,dotProduct,y]
    · intro j _ hj
      simp [Ne.symm hj]
  have hh : row (synth I C *ᵥ x) (v,i) = fun j => (CFC.sqrt C *ᵥ y) (v,j) := by
    funext j
    simp only [MultiView.Many.row, synth, Matrix.mulVec, dotProduct, of_apply]
    rw [Fintype.sum_prod_type (α₁ := I),sum_eq_single_of_mem i (mem_univ _)]
    · simp [y]
    · intro k _ hk
      simp [Ne.symm hk]
  change (∑ z : Input V I D, (if i = z.1 then (changeBasis C*CFC.sqrt C) (v,d) z.2 else 0) *
    x z) = (T C v *ᵥ row (synth I C *ᵥ x) (v,i)) d
  rw [h, ← mulVec_mulVec, hh]
  simp only [Matrix.mulVec, dotProduct, changeBasis, assemble, of_apply]
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem v (mem_univ _)]
  · simp
  · intro u _ hu
    simp [Ne.symm hu]

theorem generation_gram (hc : C.PosDef) (a b : V) (i j : I) (d e : D) :
    (generation I C * (generation I C)ᵀ) ((a,i), d) ((b,j), e) =
      if i = j then normalized C (a,d) (b,e) else 0 := by
  let G := changeBasis C * CFC.sqrt C
  have hG : G * Gᵀ = normalized C := by
    rw [show G = changeBasis C * CFC.sqrt C from rfl, transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt C), root_square hc, ← Matrix.mul_assoc]
    rfl
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single_of_mem i (mem_univ _)]
  · by_cases hi : i = j
    · subst j
      simpa only [generation, Matrix.mul_apply, G, transpose_apply, of_apply, ite_true] using
        congrArg (fun Z : Joint V D => Z (a,d) (b,e)) hG
    · simp [generation, hi, Ne.symm hi]
  · intro j _ he
    simp [generation, Ne.symm he]

theorem cross (hc : C.PosDef) : Cross (generation I C) (pairs (normalized C)) := by
  rintro ⟨a,i,j⟩ d e
  exact generation_gram hc a.val.1 a.val.2 i j d e

theorem eval_row (hc : C.PosDef) (v : Coord V I D → ℝ) (i : I) (z : V × D) :
    ((generation I C * (generation I C)ᵀ) *ᵥ v) ((z.1,i),z.2) =
      (normalized C *ᵥ slice v i) z := by
  simp only [Matrix.mulVec, dotProduct, sum_rows, generation_gram hc]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [slice]
  · intro j _ he
    simp [Ne.symm he]

theorem close (hc : C.PosDef) {h : ℝ} (hs : Small (normalized C) h) :
    Close (generation I C) h := by
  intro v
  have he : v ⬝ᵥ ((generation I C * (generation I C)ᵀ - 1) *ᵥ v) =
      ∑ i : I, slice v i ⬝ᵥ ((normalized C-1) *ᵥ slice v i) := by
    simp only [sub_mulVec, one_mulVec, dotProduct, Pi.sub_apply, sum_rows, eval_row hc, slice]
  have hv : v ⬝ᵥ v = ∑ i : I, slice v i ⬝ᵥ slice v i := by simp only [dotProduct, sum_rows, slice]
  rw [he, hv, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hs (slice v i))

end
end RowLP.Raw
