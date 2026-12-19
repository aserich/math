module
public import RowLP.Exchangeable

@[expose] public section
open MultiView.Many MultiView.Gaussian MultiView.Information
open Matrix RowLP Finset Filter Topology ProbabilityTheory MeasureTheory Real
open scoped MatrixOrder
noncomputable section
namespace RowLP.Common
variable {V D I : Type*} [Fintype V] [LinearOrder V] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] {ρ h : ℝ}

def denom (V : Type*) [Fintype V] (ρ : ℝ) : ℝ := (1-ρ)*(1+((Fintype.card V:ℝ)-1)*ρ)

def precision (V D : Type*) [Fintype V] [LinearOrder V] [DecidableEq D] (ρ : ℝ) : Joint V D :=
  Matrix.of fun i j => (if i = j then (1-ρ)⁻¹ else 0) -
    (if i.2 = j.2 then ρ/denom V ρ else 0)

theorem precision_eq (h₁ : ρ < 1) (h₂ : 0 < 1+((Fintype.card V:ℝ)-1)*ρ) :
    (equi V D ρ)⁻¹ = precision V D ρ := by
  apply Matrix.inv_eq_right_inv
  ext ⟨i,d⟩ ⟨j,e⟩
  have he : (equi V D ρ * precision V D ρ) (i,d) (j,e) =
      (equi V D ρ *ᵥ fun a => precision V D ρ a (j,e)) (i,d) := rfl
  rw [he,action]
  by_cases hd : d = e
  · subst e
    have ha := (sub_pos.mpr h₁).ne'
    have hb := h₂.ne'
    by_cases hi : i = j <;>
      simp [precision,denom,hi,Matrix.one_apply,sum_sub_distrib] <;>
      simp only [div_eq_mul_inv,mul_inv]
    · linear_combination (1-ρ)⁻¹ * (-ρ) * (mul_inv_cancel₀ hb) + (mul_inv_cancel₀ ha)
    · linear_combination (1-ρ)⁻¹ * (-ρ) * (mul_inv_cancel₀ hb)
  · simp [precision,hd]

omit [Fintype D] [DecidableEq D] in
theorem triangular_sum (f : V → V → ℝ) (hf : ∀ a b, f a b = f b a) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) + 2 * ∑ p : Edge V, f p.val.1 p.val.2 := by
  let g (t : V × V) := if t.1 < t.2 then f t.1 t.2 else 0
  have hg : (∑ t, g t) = ∑ p : Edge V, f p.val.1 p.val.2 := by
    unfold g
    rw [← sum_filter]
    exact sum_subtype _ (p:=fun t : V × V => t.1 < t.2) (by simp) (fun t : V × V => f t.1 t.2)
  have he (i j : V) : f i j = (if i = j then f i i else 0) + g (i,j) + g (j,i) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [g,h,h.ne,h.not_gt]
    · simp [h,g]
    · simp [g,h,h.ne',h.not_gt,hf i j]
  calc
    _ = ∑ i, ∑ j, ((if i = j then f i i else 0) + g (i,j) + g (j,i)) := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
    _ = _ := by
      rw [← hg,Fintype.sum_prod_type, two_mul]
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
      rw [sum_comm (f:=fun i j => g (j,i)),add_assoc]


/-- Tuple log likelihood with its common Gaussian normalization omitted. -/
def logScore (C : Joint V D) (y : Coord V I D → ℝ) (e : Tuple V I) :=
  let v : V × D → ℝ := fun z => y ((z.1,e z.1),z.2);
  -(v ⬝ᵥ (C⁻¹ *ᵥ v))/2

def within (ρ : ℝ) (y : Coord V I D → ℝ) (a : V) (i : I) :=
  -((1-ρ)⁻¹ - ρ/denom V ρ)/2 * ∑ d, y ((a,i),d)^2

omit [Fintype I] [DecidableEq I] in
theorem log_tuple (h₁ : ρ < 1) (h₂ : 0 < 1+((Fintype.card V:ℝ)-1)*ρ)
    (y : Coord V I D → ℝ) (e : Tuple V I) :
    logScore (equi V D ρ) y e = (∑ a, within ρ y a (e a)) +
      Statement.score (equi V D ρ) y e / denom V ρ := by
  let v : V × D → ℝ := fun z => y ((z.1,e z.1),z.2)
  let f (a b : V) := ∑ d, v (a,d) * ((if a = b then (1-ρ)⁻¹ else 0) -
    ρ/denom V ρ) * v (b,d)
  have he : v ⬝ᵥ (precision V D ρ *ᵥ v) = ∑ a, ∑ b, f a b := by
    rw [dotProduct,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    unfold f
    rw [sum_comm (f:=fun b d => _ * _ * v (b,d))]
    apply sum_congr rfl
    intro d _
    rw [mulVec, dotProduct, Fintype.sum_prod_type, mul_sum]
    apply sum_congr rfl
    intro b _
    rw [sum_eq_single_of_mem d (mem_univ _)]
    · simp [precision,mul_assoc]
    · intro j _ hj
      simp [precision,Ne.symm hj]
  have hf (a b : V) : f a b = f b a := by
    unfold f
    apply sum_congr rfl
    intro j _
    by_cases hab : a = b
    · rw [hab]
    · rw [ite_eq_right hab,ite_eq_right (Ne.symm hab)]
      ring
  have hw : (∑ a, within ρ y a (e a)) = -(∑ a, f a a)/2 := by
    rw [← sum_neg_distrib,sum_div]
    refine sum_congr rfl fun a _ => ?_
    simp only [within,f,ite_true,← sum_neg_distrib,sum_div,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    unfold v
    ring
  have hg : (∑ p : Edge V, f p.val.1 p.val.2) =
      -(Statement.score (equi V D ρ) y e / denom V ρ) := by
    rw [score_eq,linear,weight,sum_div,← sum_neg_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp only [f,ite_eq_right p.property.ne,pairValue,blocks,mulVec_diagonal,dotProduct,
      sum_div,← sum_neg_distrib]
    refine sum_congr rfl fun d _ => ?_
    simp only [v,entry,left,right,MultiView.Many.row]
    ring
  unfold logScore
  rw [precision_eq h₁ h₂]
  change -(v ⬝ᵥ (precision V D ρ *ᵥ v))/2 = _
  rw [he,triangular_sum f hf,hw,hg]
  ring

theorem likelihood (h₁ : ρ < 1) (h₂ : 0 < 1+((Fintype.card V:ℝ)-1)*ρ)
    (y : Coord V I D → ℝ) {z : Tuple V I → ℝ} (hz : Rows z) :
    value (logScore (equi V D ρ) y) z = (∑ a, ∑ i, within ρ y a i) +
      value (Statement.score (equi V D ρ) y) z / denom V ρ := by
  unfold value
  simp_rw [log_tuple h₁ h₂, mul_add, mul_div_assoc', mul_sum, sum_add_distrib, sum_div]
  rw [sum_comm (f:=fun e a => z e * within ρ y a (e a))]
  simp_rw [fun a => hz.eval a (within ρ y a)]

