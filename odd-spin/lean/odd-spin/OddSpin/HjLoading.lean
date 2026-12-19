module

public import OddSpin.HjHeat

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

abbrev V3 := Fin 3 → ℝ
abbrev Loading := Fin 3 → V3
def varRow (c : V3) : ℝ≥0 := ⟨energy c,energy_nn _⟩
def kick (C : Loading) (w : V3) : V3 := fun i => dot (C i) w
abbrev triple := normals (Fin 3)

theorem kick_law (C : Loading) (i : Fin 3) :
    HasLaw (fun w => kick C w i) (lawV (varRow (C i))) triple := dot_law _ rfl

theorem kick_cts (C : Loading) : Continuous (kick C) := by
  unfold kick dot;fun_prop

theorem kick_int (C : Loading) (i : Fin 3) : Integrable (fun w => kick C w i) triple :=
  by
    have h := (kick_law C i).integrable_comp (id_int (varRow (C i)))
    exact h

theorem kick_zero (C : Loading) (i : Fin 3) : (∫ w, kick C w i ∂triple) = 0 :=
  ((kick_law C i).integral_comp (id_int _).aestronglyMeasurable).trans integral_id_gaussianReal

theorem norm_coordinate (h : V3) : ∃ i, ‖h‖ = |h i| := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun i => |h i|) Finset.univ_nonempty
  refine ⟨i,le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr ?_) ?_⟩
  · intro j; exact hi j (Finset.mem_univ _)
  · exact norm_le_pi_norm h i

theorem exp_kick_norm (C : Loading) (a : ℝ) :
    Integrable (fun w => exp (a*‖kick C w‖)) triple := by
  let f (i : Fin 3) (w : V3) := exp (a*|kick C w i|)
  have hi (i : Fin 3) : Integrable (f i) triple :=
    by
      have h := (kick_law C i).integrable_comp (integrable_exp_abs (varRow (C i)) a)
      exact h
  apply (integrable_finsetSum (Finset.univ : Finset (Fin 3)) (fun i _ => hi i)).mono'
  · exact (Real.continuous_exp.comp (continuous_const.mul (kick_cts C).norm)).aestronglyMeasurable
  filter_upwards with w
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  obtain ⟨i,hi⟩ := norm_coordinate (kick C w)
  rw [hi]
  exact Finset.single_le_sum (f:=fun i => f i w) (fun _ _ => (exp_pos _).le) (Finset.mem_univ i)

def Calm (F : V3 → ℝ) := ∀ x y, F x ≤ F y + ‖x-y‖

variable {F : V3 → ℝ}

theorem Calm.cont (h : Calm F) : Continuous F :=
  (LipschitzWith.of_le_add_mul 1 (by simpa only [Calm,dist_eq_norm,NNReal.coe_one,one_mul] using h)).continuous

theorem Calm.norm (h : Calm F) (x v : V3) :
    |F (x+v)| ≤ |F x| + ‖v‖ := by
  have a := h (x+v) x
  have c := h x (x+v)
  rw [add_sub_cancel_left] at a
  rw [show x-(x+v) = -v by abel,norm_neg] at c
  rw [abs_le]
  constructor <;> linarith [le_abs_self (F x),neg_le_abs (F x)]

theorem Calm.integrable (h : Calm F) (x : V3) (C : Loading) :
    Integrable (fun w => F (x+kick C w)) triple := by
  refine ((integrable_const |F x|).add (exp_kick_norm C 1)).mono'
    (h.cont.comp (continuous_const.add (kick_cts C))).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs,Pi.add_apply,one_mul]
  exact (h.norm x _).trans (add_le_add_right (by linarith [add_one_le_exp ‖kick C w‖]) _)

theorem Calm.integrable_exp (h : Calm F) (x : V3) (C : Loading) {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun w => exp (m * F (x+kick C w))) triple := by
  refine ((exp_kick_norm C m).const_mul (exp (m*|F x|))).mono'
    (Real.continuous_exp.comp (continuous_const.mul
      (h.cont.comp (continuous_const.add (kick_cts C))))).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),←exp_add,exp_le_exp,←mul_add]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h.norm x _)) hm

end
end OddSpin.HJ

