module

public import RowLP.RawResult
public import RowLP.Padding

@[expose] public section

/-! Raw covariances with heterogeneous view dimensions. Independent
spectator coordinates are fixed by the symmetric whitening map. -/

namespace RowLP.Raw
open Matrix MultiView.Many MultiView.Many.Padding MultiView.Information Finset
open scoped MatrixOrder
noncomputable section

variable {D : Type*} [Fintype D] [DecidableEq D] {A : Matrix D D ℝ}

/-- A unit eigenvector with eigenvalue one stays fixed. -/
theorem fix_vector (ha : A.PosDef) {x : D → ℝ} (hx : A *ᵥ x = x) :
    normalizer A *ᵥ x = x := by
  have hs : (CFC.sqrt A).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have h : CFC.sqrt A *ᵥ x = x := by
    apply (Matrix.PosDef.one.add_posSemidef hs).mulVec_injective
    rw [add_mulVec,one_mulVec,mulVec_mulVec,CFC.sqrt_mul_sqrt_self _ ha.posSemidef.nonneg,
      hx,add_mulVec,one_mulVec,add_comm]
  calc
    normalizer A *ᵥ x = normalizer A *ᵥ CFC.sqrt A *ᵥ x := by rw [h]
    _ = x := by rw [mulVec_mulVec,normalizer_unit ha,one_mulVec]

theorem fix_column (ha : A.PosDef) (d : D)
    (hd : ∀ e, A e d = (1 : Matrix D D ℝ) e d) :
    ∀ e, normalizer A e d = (1 : Matrix D D ℝ) e d := by
  have hx : A *ᵥ Pi.single d 1 = Pi.single d 1 := by
    funext e
    simpa [mulVec_single,Matrix.col, Matrix.one_apply,Pi.single_apply] using hd e
  intro e
  simpa [mulVec_single,Matrix.col,Matrix.one_apply,Pi.single_apply] using
    congrFun (fix_vector ha hx) e

variable {V I : Type*} [Fintype V] [LinearOrder V] (o : D → V) {C : Matrix D D ℝ}

theorem pad_positive (hc : C.PosDef) : (pad o C).PosDef := by
  have hs : (pad o C).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    constructor
    · ext i j
      simp only [conjTranspose_apply, star_trivial,pad,of_apply]
      have he : C j.2 i.2 = C i.2 j.2 := by simpa using hc.1.apply i.2 j.2
      have ht : (1 : Joint V D) j i = (1 : Joint V D) i j := by
        by_cases h : i = j
        · rw [h]
        · rw [one_apply_ne h, one_apply_ne (Ne.symm h)]
      simp only [he, and_comm,ht]
    · intro v
      have h1 := hc.posSemidef.dotProduct_mulVec_nonneg (v ∘ embed o)
      have h2 : (v ∘ embed o) ⬝ᵥ (v ∘ embed o) ≤ v ⬝ᵥ v := by
        rw [dotProduct,dotProduct,Fintype.sum_prod_type_right (α₁ := V) (α₂ := D)]
        exact sum_le_sum fun i _ => single_le_sum (f := fun a => v (a,i)*v (a,i))
          (fun _ _ => mul_self_nonneg _) (mem_univ (o i))
      have hx := pad_eval o C v
      rw [sub_mulVec,one_mulVec,dotProduct_sub,sub_mulVec,one_mulVec,dotProduct_sub] at hx
      rw [star_trivial] at h1 ⊢
      linarith
  exact hs.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [pad_det]; exact (C.isUnit_iff_isUnit_det).mp hc.isUnit))

theorem retained_covariance [Fintype I] [DecidableEq I]
    (hc : C.PosDef) (i j : I) (d f : D) :
    let G := synth I (pad o C)
    (G * Gᵀ) ((o d,i),d) ((o f,j),f) = if i = j then C d f else 0 := by
  dsimp only
  rw [gram (pad_positive o hc)]
  exact congrArg (fun x => if i = j then x else 0) (embed_entry o C d f)

theorem slot_column (hc : C.PosDef) {v : V} {d : D} (h : v ≠ o d) (e : D) :
    T (pad o C) v e d = (1 : Matrix D D ℝ) e d := by
  apply fix_column (marg_pos (pad_positive o hc) v)
  intro k
  simp [marg,block,pad,keep,h,Matrix.one_apply]

theorem slot_row (hc : C.PosDef) {v : V} {d : D} (h : v ≠ o d) (e : D) :
    T (pad o C) v d e = (1 : Matrix D D ℝ) d e := by
  have ht : (T (pad o C) v)ᵀ = T (pad o C) v := by
    rw [T,normalizer,transpose_nonsing_inv,root_symm]
  rw [← ht,transpose_apply,slot_column o hc h]
  simp [Matrix.one_apply,eq_comm]

theorem mask_standardize (hc : C.PosDef) (Y : Coord V I D → ℝ) :
    standardize (pad o C) (fill o (extract o Y)) =
      fill o (extract o (standardize (pad o C) Y)) := by
  funext t
  rcases t with ⟨⟨v,i⟩,d⟩
  by_cases h : v = o d
  · subst v
    simp only [standardize, fill, extract, ite_true, Matrix.mulVec, dotProduct,MultiView.Many.row]
    apply sum_congr rfl
    intro f _
    by_cases hf : o d = o f
    · simp [hf]
    · have hn : d ≠ f := fun he => hf (congrArg o he)
      simp [slot_column o hc hf,one_apply_ne hn]
  · simp only [standardize, fill, extract, ite_eq_right h, Matrix.mulVec, dotProduct,
      MultiView.Many.row,slot_row o hc h]
    rw [sum_eq_single_of_mem d (mem_univ _)]
    · simp [h]
    · intro f _ hf
      simp [one_apply_ne (Ne.symm hf)]

end
end RowLP.Raw
