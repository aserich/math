module

public import RowLP.Whitening

@[expose] public section

/-! Determinants introduced by a coordinate change within views cancel
in the Gaussian mutual information of every cut. -/

namespace RowLP.Raw
open Matrix Finset MultiView.Many MultiView.Information
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem restrict_left (P X : Matrix J J ℝ) (p : J → Prop) [DecidablePred p]
    (hp : ∀ i, p i → ∀ j, ¬p j → P i j = 0) :
    (P*X).toBlock p p = P.toBlock p p * X.toBlock p p := by
  ext i j
  simp only [toBlock_apply, Matrix.mul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  have h : ∑ k : {x // ¬p x}, P i.val k.val * X k.val j.val = 0 :=
    sum_eq_zero fun k _ => by rw [hp _ i.property _ k.property, zero_mul]
  rw [h,add_zero]

omit [DecidableEq J] in
theorem restrict_congruence (P X : Matrix J J ℝ) (p : J → Prop) [DecidablePred p]
    (hp : ∀ i, p i → ∀ j, ¬p j → P i j = 0) :
    (P*X*Pᵀ).toBlock p p = P.toBlock p p * X.toBlock p p * (P.toBlock p p)ᵀ := by
  rw [← restrict_left P X p hp]
  have eq := congrArg Matrix.transpose (restrict_left P (P*X)ᵀ p hp)
  have tr (A : Matrix J J ℝ) : (A.toBlock p p)ᵀ = Aᵀ.toBlock p p := rfl
  rw [tr, transpose_mul P (P*X)ᵀ, transpose_transpose,
    transpose_mul (P.toBlock p p), tr, transpose_transpose] at eq
  exact eq

theorem invariant (P X : Matrix J J ℝ) (p : J → Prop) [DecidablePred p]
    (hu : IsUnit P) (hp : ∀ i, p i → ∀ j, ¬p j → P i j = 0)
    (hn : ∀ i, ¬p i → ∀ j, p j → P i j = 0) :
    logCut (P*X*Pᵀ) p = logCut X p := by
  have hpn : ∀ i, ¬p i → ∀ j, ¬¬p j → P i j = 0 :=
    fun i hi j hj => hn i hi j (not_not.mp hj)
  have hd : P.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _ |>.mp hu).ne_zero
  have hs : P.det = (P.toBlock p p).det *
      (P.toBlock (fun i => ¬p i) (fun i => ¬p i)).det := P.twoBlockTriangular_det p hn
  rw [logCut,logCut, restrict_congruence P X p hp, restrict_congruence P X _ hpn]
  simp only [det_mul,det_transpose]
  congr 2
  generalize (X.toBlock p p).det = x
  generalize (X.toBlock (fun i => ¬p i) (fun i => ¬p i)).det = y
  have he : (P.toBlock p p).det*x*(P.toBlock p p).det *
      ((P.toBlock (fun i => ¬p i) (fun i => ¬p i)).det*y*
       (P.toBlock (fun i => ¬p i) (fun i => ¬p i)).det) = P.det^2*(x*y) := by
    rw [hs]
    ring
  rw [he,show P.det * X.det * P.det = P.det^2 * X.det by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hd)]

variable {V D : Type*} [Fintype V] [LinearOrder V] [Fintype D] [DecidableEq D]
  {C : Joint V D}

theorem normalized_cut (hc : C.PosDef) (B : Finset V) :
    cut (normalized C) B = cut C B := by
  apply invariant _ _ _ (basis_unit hc)
  · intro i hi j hj
    have h : i.1 ≠ j.1 := fun he => hj (show j.1 ∈ B from he ▸ (show i.1 ∈ B from hi))
    simp [changeBasis,assemble,h]
  · intro i hi j hj
    have h : i.1 ≠ j.1 := fun he => hi (show i.1 ∈ B from he.symm ▸ (show j.1 ∈ B from hj))
    simp [changeBasis,assemble,h]

end
end RowLP.Raw
