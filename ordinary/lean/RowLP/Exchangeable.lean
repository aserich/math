module
public import RowLP.Common
public import RowLP.Statement
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

@[expose] public section
open MultiView.Many MultiView.Gaussian MultiView.Information
open Matrix RowLP Finset Filter Topology ProbabilityTheory MeasureTheory Real
open scoped MatrixOrder
noncomputable section
namespace RowLP.Common
variable {V D I : Type*} [Fintype V] [LinearOrder V] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] {ρ h : ℝ}

/-- Unit covariance within a view and ρ I across views. -/
def equi (V D : Type*) [LinearOrder V] [DecidableEq D] (ρ : ℝ) : Joint V D :=
  Matrix.of fun i j => if i.2 = j.2 then (if i.1 = j.1 then 1 else ρ) else 0

omit [Fintype V] [Fintype D] in
theorem symm : (equi V D ρ)ᵀ = equi V D ρ := by
  ext i j
  simp [equi,eq_comm]

omit [Fintype V] [Fintype D] in
theorem herm : (equi V D ρ).IsHermitian := by
  rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,symm]

omit [Fintype V] [Fintype D] in
theorem unit_block (v : V) : Raw.marg (equi V D ρ) v = 1 := by
  ext i j
  simp [Raw.marg,Raw.block,equi,Matrix.one_apply]

theorem normalized : Raw.normalized (equi V D ρ) = equi V D ρ := by
  have he : Raw.changeBasis (equi V D ρ) = 1 := by
    ext ⟨i,j⟩ ⟨a,b⟩
    simp [Raw.changeBasis,Raw.assemble,Raw.T,unit_block,Raw.normalizer,
      CFC.sqrt_one,Matrix.one_apply,ite_and]
  rw [Raw.normalized,he,one_mul,transpose_one,mul_one]

omit [Fintype V] [Fintype D] in
theorem pairs_eq : pairs (equi V D ρ) = blocks D ρ := by
  funext p
  ext i j
  simp [pairs,equi,blocks,diagonal_apply,ne_of_lt p.property]

omit [Fintype I] [DecidableEq I] in
theorem score_eq (y : Coord V I D → ℝ) :
    Statement.score (equi V D ρ) y = linear (blocks D ρ) y := by
  have he : Raw.coefficients (equi V D ρ) = blocks D ρ := by
    funext p
    rw [← pairs_eq]
    change (Raw.marg _ _)⁻¹ * pairs (equi V D ρ) p * (Raw.marg _ _)⁻¹ = _
    rw [unit_block,unit_block,inv_one,one_mul,mul_one]
  rw [← he]
  rfl

theorem action (x : V × D → ℝ) (i : V) (j : D) :
    (equi V D ρ *ᵥ x) (i,j) =
      (1-ρ)*x (i,j) + ρ * ∑ u, x (u,j) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, ← sum_ite_eq_of_mem univ i
    (fun u => (1-ρ)*x (u,j)) (mem_univ i), mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · by_cases hi : i = u <;> simp [equi,hi]
    ring
  · intro l _ hl
    simp [equi,Ne.symm hl]

theorem small :
    Small (equi V D ρ) (((Fintype.card V:ℝ)-1)*|ρ|) := by
  refine MultiView.Common.row_bound (by rw [transpose_sub,symm,transpose_one]) ?_
  rintro ⟨i,j⟩
  rw [Fintype.sum_prod_type]
  have h (u : V) :
      ∑ l : D, |(equi V D ρ - 1) (i,j) (u,l)| = |ρ| - (if i=u then |ρ| else 0) := by
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · by_cases hi : i = u <;> simp [equi,hi]
    · intro l _ hl
      simp [equi,Ne.symm hl]
  simp_rw [h]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq,ite_eq_left (mem_univ _)]
  exact le_of_eq (by ring)


theorem row_eigen (t : ℝ) :
    t ∈ spectrum ℝ (equi V D ρ) ↔
      ∃ x : V × D → ℝ, x ≠ 0 ∧ ∀ i j,
        (1-ρ)*x (i,j) + ρ * ∑ u, x (u,j) = t*x (i,j) := by
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro ht
    obtain ⟨x,hx⟩ := ht.exists_hasEigenvector
    refine ⟨x,hx.2,fun i j => ?_⟩
    rw [← action]
    exact congrFun (hx.apply_eq_smul) (i,j)
  · rintro ⟨x,hx,h⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector (x:=x)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hx⟩
    funext ⟨i,j⟩
    rw [toLin'_apply,action]
    exact h i j

theorem two_values {t : ℝ} (ht : t ∈ spectrum ℝ (equi V D ρ)) :
    t = 1-ρ ∨ t = 1+((Fintype.card V:ℝ)-1)*ρ := by
  obtain ⟨x,hx,h⟩ := (row_eigen _).mp ht
  obtain ⟨⟨i,j⟩,hne⟩ := Function.ne_iff.mp hx
  change x (i,j) ≠ 0 at hne
  refine or_iff_not_imp_left.mpr fun hne' => ?_
  have hu (u) : x (u,j) = x (i,j) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne')
    linarith only [h u j,h i j]
  have he := h i j
  rw [sum_congr rfl (fun u _ => hu u),sum_const,card_univ,nsmul_eq_mul] at he
  exact mul_right_cancel₀ hne (by linarith only [he])

theorem equi_pos (h₁ : ρ < 1) (h₂ : 0 < 1+((Fintype.card V:ℝ)-1)*ρ) :
    (equi V D ρ).PosDef := by
  have ha : (equi V D ρ).IsHermitian := herm
  refine ha.posDef_iff_eigenvalues_pos.mpr fun j => ?_
  rcases two_values (ha.eigenvalues_mem_spectrum_real j) with hh|hh
  · rw [hh];linarith
  · rw [hh];exact h₂

theorem spectrum_eq [Nontrivial V] [Nonempty D] :
    spectrum ℝ (equi V D ρ) = {1-ρ,1+((Fintype.card V:ℝ)-1)*ρ} := by
  obtain ⟨i,a,hne⟩ := exists_pair_ne V
  obtain ⟨j⟩ := ‹Nonempty D›
  ext t
  change t ∈ spectrum ℝ (equi V D ρ) ↔ t = 1-ρ ∨ t = 1+((Fintype.card V:ℝ)-1)*ρ
  refine ⟨two_values,fun h => (row_eigen _).mpr ?_⟩
  rcases h with rfl|rfl
  · let x (v : V × D) : ℝ := (if v.1=i then 1 else 0) - (if v.1=a then 1 else 0)
    refine ⟨x,fun h => ?_,fun u l => ?_⟩
    · simpa [x,hne] using congrFun h (i,j)
    · simp [x,sum_sub_distrib]
  · refine ⟨fun _ => 1,fun h => ?_,fun u l => ?_⟩
    · simpa using congrFun h (i,j)
    · rw [sum_const,card_univ,nsmul_eq_mul];ring

theorem exact_norm [Nonempty V] [Nonempty D] :
    Small (equi V D ρ) h ↔ ((Fintype.card V:ℝ)-1)*|ρ| ≤ h := by
  constructor
  · intro hs
    let x := fun _ : V × D => (1:ℝ)
    have hpos : 0 < x ⬝ᵥ x := by simp [dotProduct,x];positivity
    have hu := hs x
    have he : (equi V D ρ - 1) *ᵥ x = (((Fintype.card V:ℝ)-1)*ρ) • x := by
      rw [sub_mulVec,one_mulVec]
      funext ⟨i,j⟩
      simp only [Pi.sub_apply,action,x,sum_const,card_univ,nsmul_eq_mul,Pi.smul_apply,smul_eq_mul]
      ring
    have hc : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
    rw [he,dotProduct_smul,smul_eq_mul,abs_mul,abs_of_pos hpos,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hc)] at hu
    exact le_of_mul_le_mul_right hu hpos
  · intro hh x
    exact (small x).trans (mul_le_mul_of_nonneg_right hh (self_nonneg x))
end RowLP.Common
