module

public import RowLP.Result
public import MultiView.Common

@[expose] public section

/-! Shared standard normal plus independent noise, for every fixed view set. -/

namespace RowLP.Common
open MultiView.Gaussian MultiView.Many Matrix Finset Real
noncomputable section

variable {V I D : Type*} [Fintype V] [LinearOrder V] [DecidableEq I] [DecidableEq D] [Fintype I] [Fintype D]

abbrev Source (V I D : Type*) := Option V × I × D

/-- The 'none' coordinate is common to the views. A 'some' coordinate is
specific to a single view. -/
def mixing (ρ : ℝ) : Matrix (Coord V I D) (Source V I D) ℝ :=
  Matrix.of fun x y =>
    if (x.1.2,x.2) = y.2 then
      match y.1 with
      | none => √ρ
      | some k => if x.1.1 = k then √(1-ρ) else 0
    else 0

def blocks (D : Type*) [DecidableEq D] (ρ : ℝ) (_ : Edge V) : Matrix D D ℝ :=
  Matrix.diagonal fun _ => ρ

theorem mixing_apply (ρ : ℝ) (x : Source V I D → ℝ) (k : V) (i : I) (d : D) :
    (mixing ρ *ᵥ x) ((k,i),d) =
      √ρ * x (none,i,d) + √(1-ρ) * x (some k,i,d) := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp only [mixing, Matrix.of_apply, ite_mul, zero_mul]
  simp

theorem gram_apply {ρ : ℝ} (hn : 0 ≤ ρ) (hu : ρ ≤ 1)
    (x y : Coord V I D) :
    ((mixing ρ : Matrix (Coord V I D) (Source V I D) ℝ) * (mixing ρ : Matrix (Coord V I D) (Source V I D) ℝ)ᵀ) x y =
      if (x.1.2,x.2) = (y.1.2,y.2) then (if x.1.1 = y.1.1 then 1 else ρ) else 0 := by
  rcases x with ⟨⟨a,i⟩,d⟩
  rcases y with ⟨⟨b,j⟩,e⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [mixing, Matrix.of_apply, transpose_apply, ite_mul, zero_mul]
  by_cases h : (j,e) = (i,d)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    by_cases hab : a = b
    · subst b
      simp [← sq, Real.sq_sqrt hn, Real.sq_sqrt (sub_nonneg.mpr hu)]
    · simp [hab, Ne.symm hab, ← sq, Real.sq_sqrt hn]
  · have hh : ¬(j = i ∧ e = d) := fun his => h (Prod.ext his.1 his.2)
    have hh' : ¬(i = j ∧ d = e) := fun his => h (Prod.ext his.1.symm his.2.symm)
    simp [hh, hh']

theorem cross {ρ : ℝ} (hn : 0 ≤ ρ) (hu : ρ ≤ 1) :
    Cross (mixing ρ : Matrix (Coord V I D) (Source V I D) ℝ) (blocks D ρ) := by
  intro p d e
  rw [gram_apply hn hu]
  have hne : p.1.val.1 ≠ p.1.val.2 := ne_of_lt p.1.property
  simp [left, right, hne, blocks, Matrix.diagonal_apply, ite_and]

theorem close {ρ : ℝ} (hn : 0 ≤ ρ) (hu : ρ ≤ 1) :
    Close (mixing ρ : Matrix (Coord V I D) (Source V I D) ℝ) ((Fintype.card V:ℝ)*ρ) := by
  let G : Matrix (Coord V I D) (Source V I D) ℝ := mixing ρ
  apply MultiView.Common.row_bound (B := G*Gᵀ-1) (by simp)
  rintro ⟨⟨k,i⟩,d⟩
  rw [coord_sum, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _k : V, ρ := by
      apply sum_le_sum
      intro l _
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · rw [sum_eq_single_of_mem d (mem_univ _)]
        · by_cases h : k = l <;>
            simp [Matrix.sub_apply, G, gram_apply hn hu, h, abs_of_nonneg hn]
          exact hn
        · intro e _ he
          simp [Matrix.sub_apply, G, gram_apply hn hu, Ne.symm he]
      · intro j _ hj
        simp [Matrix.sub_apply, G, gram_apply hn hu, Ne.symm hj]
    _ = _ := by simp

omit [Fintype V] [DecidableEq I] [Fintype I] in
theorem energy_common (ρ : ℝ) (k : Edge V) :
    frob (blocks D ρ k) = (Fintype.card D : ℝ) * ρ^2 := by
  simp [blocks, frob, dotProduct, diagonal_apply, pow_two]

end
end RowLP.Common
