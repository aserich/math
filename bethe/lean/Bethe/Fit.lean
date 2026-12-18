module
public import Bethe.EdgeBounds

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Channel
open scoped Classical

variable {c w x y u v x' y' u' v' : ℝ}

/-- Cavity probabilities u,v, including the endpoints of the closed square. -/
structure Fit (c w x y u v : ℝ) : Prop where
  hu : UnitProb u
  hv : UnitProb v
  left : x * M c w u v = u * plus w v
  right : y * M c w u v = v * plus w u

namespace Fit

theorem flip (h : Fit c w x y u v) : Fit c w y x v u :=
  ⟨h.hv,h.hu,by rw [Channel.symm];exact h.right,by rw [Channel.symm];exact h.left⟩

theorem marginal (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v) : UnitProb x := by
  have hm := Channel.pos hc hw h.hu h.hv
  have hp := plus_pos hw h.hv
  constructor
  · exact nonneg_of_mul_nonneg_left (h.left.trans_ge (mul_nonneg h.hu.1 hp.le)) hm
  apply le_of_mul_le_mul_right _ hm
  rw [one_mul,h.left,Channel.split]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.hu.2) (minus_pos hc hw h.hv).le)

def denom (c w y u : ℝ) := y * minus c w u + (1-y)*plus w u
def backward (c w y u : ℝ) := y * minus c w u / denom c w y u

theorem denom_pos (hc : 0 < c) (hw : 0 ≤ w) (hy : UnitProb y) (hu : UnitProb u) :
    0 < denom c w y u := by
  rcases hy.1.eq_or_lt with h|h
  · rw [← h,denom,zero_mul,zero_add,sub_zero,one_mul]
    exact plus_pos hw hu
  exact add_pos_of_pos_of_nonneg (mul_pos h (minus_pos hc hw hu))
    (mul_nonneg (sub_nonneg.mpr hy.2) (plus_pos hw hu).le)

theorem backward_unit (hc : 0 < c) (hw : 0 ≤ w) (hy : UnitProb y) (hu : UnitProb u) :
    UnitProb (backward c w y u) := by
  have ht := denom_pos hc hw hy hu
  refine ⟨div_nonneg (mul_nonneg hy.1 (minus_pos hc hw hu).le) ht.le,?_⟩
  rw [backward,div_le_iff₀ ht,one_mul]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hy.2) (plus_pos hw hu).le)

theorem backward_eq (hc : 0 < c) (hw : 0 ≤ w) (hy : UnitProb y) (hu : UnitProb u) :
    y * M c w u (backward c w y u) = backward c w y u * plus w u := by
  rw [Channel.symm,Channel.split,backward]
  have ht := denom_pos hc hw hy hu
  field_simp
  unfold denom; ring

theorem exists_fit (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) (hy : UnitProb y) :
    ∃ u v, Fit c w x y u v := by
  let f (u : ℝ) := u * plus w (backward c w y u) - x * M c w u (backward c w y u)
  have hg : ContinuousOn (backward c w y) (Set.Icc 0 1) := by
    apply ContinuousOn.div (f:=fun t => y * minus c w t) (g:=denom c w y)
    · unfold minus; fun_prop
    · unfold denom minus plus; fun_prop
    exact fun t ht => (denom_pos hc hw hy ht).ne'
  have hf : ContinuousOn f (Set.Icc 0 1) := by unfold f M same plus; fun_prop
  have h0 : UnitProb 0 := ⟨le_rfl,zero_le_one⟩
  have h1 : UnitProb 1 := ⟨zero_le_one,le_rfl⟩
  have a : f 0 ≤ 0 := by
    unfold f; rw [zero_mul]
    exact sub_nonpos.mpr (mul_nonneg hx.1
      (Channel.pos hc hw h0 (backward_unit hc hw hy h0)).le)
  have b : 0 ≤ f 1 := by
    unfold f
    rw [show M c w 1 (backward c w y 1) = plus w (backward c w y 1) by simp [M,same,plus]]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hx.2 (plus_pos hw (backward_unit hc hw hy h1)).le)
  obtain ⟨u,hu,h⟩ := intermediate_value_Icc zero_le_one hf (show (0:ℝ) ∈ Set.Icc _ _ from ⟨a,b⟩)
  exact ⟨u,_,hu,backward_unit hc hw hy hu,(sub_eq_zero.mp h).symm,backward_eq hc hw hy hu⟩

theorem W_flip (c w : ℝ) (i j : Bool) : W c w (i,j) = W c w (j,i) := by
  cases i <;> cases j <;> rfl

def atom (c w u v : ℝ) (z : Bool × Bool) :=
  mass u z.1 * mass v z.2 * W c w z / M c w u v

theorem atom_flip (c w u v : ℝ) (i j : Bool) :
    atom c w u v (i,j) = atom c w v u (j,i) := by
  simp only [atom,Channel.symm c w u v,W_flip c w i j,mul_comm (mass u i) (mass v j)]

theorem row (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v) (i : Bool) :
    ∑ j, atom c w u v (i,j) = mass x i := by
  simp only [atom,← Finset.sum_div,mul_assoc,W_flip c w i]
  rw [← Finset.mul_sum,column,div_eq_iff (Channel.pos hc hw h.hu h.hv).ne']
  exact (posterior h.left i).symm

def joint (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v) : Dist (Bool × Bool) :=
  ⟨atom c w u v,fun z => div_nonneg (mul_nonneg (mul_nonneg (mass_nn h.hu _) (mass_nn h.hv _))
    (W_pos hc hw _).le) (Channel.pos hc hw h.hu h.hv).le,by
      rw [Fintype.sum_prod_type];simp only [row hc hw h];simp⟩

theorem coupled (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v) :
    Coupled x y (joint hc hw h) := by
  constructor
  · intro f
    change (∑ z, atom c w u v z * f z.1) = _
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_mul,row hc hw h,mean_eq]
  intro f
  change (∑ z, atom c w u v z * f z.2) = _
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [atom_flip c w u v,← Finset.sum_mul,row hc hw h.flip,mean_eq]

theorem ref_eq (hc : 0 < c) (hw : 0 ≤ w) (h : Fit c w x y u v) (z : Bool × Bool) :
    joint hc hw h z = Dual.ref c w x y (M c w u v) (response c w v) (response c w u) z := by
  change atom c w u v z = _
  have hm := Channel.pos hc hw h.hu h.hv
  have ha := resp_pos hc hw h.hu z.2
  have hb := resp_pos hc hw h.hv z.1
  have hy := posterior h.flip.left z.2
  rw [Channel.symm] at hy
  unfold atom Dual.ref
  field_simp
  linear_combination -(mass y z.2 * M c w u v * W c w z) * posterior h.left z.1 -
    (mass u z.1 * response c w v z.1 * W c w z) * hy

end Fit
end
end Bethe
