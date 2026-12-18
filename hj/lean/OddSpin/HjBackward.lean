module

public import OddSpin.HjLoading

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

def backward (m : ℝ) (C : Loading) (F : V3 → ℝ) (x : V3) :=
  if 0 < m then log (∫ w, exp (m * F (x+kick C w)) ∂triple)/m
  else ∫ w, F (x+kick C w) ∂triple

variable {F : V3 → ℝ}

theorem Calm.backward (h : Calm F) (C : Loading) (m : ℝ) :
    Calm (OddSpin.HJ.backward m C F) := by
  intro x y
  let d := ‖x-y‖
  have he (w : V3) : F (x+kick C w) ≤ F (y+kick C w) + d := by
    simpa only [add_sub_add_right_eq_sub,d] using h (x+kick C w) (y+kick C w)
  unfold OddSpin.HJ.backward
  split
  next hm =>
    have hu := h.integrable_exp y C hm.le
    have hv := h.integrable_exp x C hm.le
    have hl := integral_mono hv (hu.mul_const (exp (m*d))) (by
      intro w
      dsimp
      rw [←exp_add,exp_le_exp,←mul_add]
      exact mul_le_mul_of_nonneg_left (he w) hm.le)
    rw [integral_mul_const] at hl
    have hv' := Real.log_le_log (integral_exp_pos hv) hl
    rw [log_mul (integral_exp_pos hu).ne' (exp_pos _).ne',log_exp] at hv'
    rw [div_le_iff₀ hm,add_mul,div_mul_cancel₀ _ hm.ne']
    linarith
  next =>
    have hl := integral_mono (h.integrable x C) ((h.integrable y C).add (integrable_const d)) he
    simpa only [Pi.add_apply,integral_add (h.integrable y C) (integrable_const d),
      integral_const,probReal_univ,one_smul] using hl

theorem Calm.jensen (h : Calm F) (C : Loading) (x : V3) (m : ℝ) :
    (∫ w, F (x+kick C w) ∂triple) ≤ OddSpin.HJ.backward m C F x := by
  unfold OddSpin.HJ.backward
  split
  next hm =>
    let T := m * ∫ w, F (x+kick C w) ∂triple
    let u := fun w => F (x+kick C w)
    have hu : Integrable u triple := h.integrable x C
    have hv := h.integrable_exp x C hm.le
    have he (w : V3) : m*u w - T + 1 ≤ exp (m*u w)/exp T := by
      rw [←exp_sub]; exact add_one_le_exp _
    have hi : Integrable (fun w => m * u w - T) triple := (hu.const_mul m).sub (integrable_const T)
    have hl := integral_mono (hi.add (integrable_const (1:ℝ))) (hv.div_const (exp T)) he
    simp only [Pi.add_apply] at hl
    rw [integral_add hi (integrable_const _),
      integral_sub (hu.const_mul _) (integrable_const _),integral_const,integral_const,
      integral_const_mul,integral_div] at hl
    simp only [u,T,probReal_univ,one_smul,sub_self,zero_add] at hl
    rw [le_div_iff₀ hm, mul_comm,←Real.exp_le_exp,exp_log (integral_exp_pos hv)]
    exact (one_le_div (exp_pos _)).mp hl
  next => exact le_rfl

end
end OddSpin.HJ

