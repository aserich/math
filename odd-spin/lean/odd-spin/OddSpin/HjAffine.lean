module

public import OddSpin.HjBackward

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

variable {m : ℝ} {F : V3 → ℝ} {k : ℝ} {v : ℝ≥0}

lemma affine_kick_int (d m : ℝ) (C : Loading) (i : Fin 3) :
    Integrable (fun w => exp (m*(d+kick C w i))) triple ∧
    (∫ w, exp (m*(d+kick C w i)) ∂triple) =
      exp (m*(d+m*varRow (C i)/2)) := by
  have hi := (kick_law C i).integrable_comp (integrable_exp_mul_gaussianReal
    (μ:=0) (v:=varRow (C i)) m)
  have he := mgf_gaussianReal (kick_law C i) m
  unfold mgf at he
  simp_rw [mul_add m d,exp_add]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,he]
  congr 2
  ring

theorem affine_lower (hf : Calm F) (C : Loading) (i : Fin 3)
    (hl : ∀ x, k + x i ≤ F x) (hm : 0 ≤ m) (x : V3) :
    k + m*varRow (C i)/2 + x i ≤ backward m C F x := by
  have he (w : V3) : k+x i+kick C w i ≤ F (x+kick C w) := by
    rw [add_assoc]; exact hl (x+kick C w)
  unfold backward
  split
  next hpos =>
    have hg := affine_kick_int (k+x i) m C i
    have hu := hf.integrable_exp x C hm
    have ht := integral_mono hg.1 hu (fun w => exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (he w) hm))
    rw [hg.2] at ht
    rw [le_div_iff₀ hpos,←exp_le_exp,exp_log (integral_exp_pos hu)]
    apply le_trans _ ht
    exact le_of_eq (by congr 1;ring)
  next hneg =>
    have h0 := le_antisymm (not_lt.mp hneg) hm
    have ht := integral_mono ((integrable_const (k+x i)).add (kick_int C i))
      (hf.integrable x C) he
    simpa only [Pi.add_apply,integral_add (integrable_const (k+x i)) (kick_int C i),
      kick_zero,add_zero,integral_const,probReal_univ,one_smul,h0,zero_mul,zero_div] using ht

theorem heat_lower (hf : Calm F) (C : Loading) (i : Fin 3)
    (hl : ∀ x, k + heat v (x i) ≤ F x) (m : ℝ) (x : V3) :
    k + heat (varRow (C i)+v) (x i) ≤ backward m C F x := by
  have h := heat_step (varRow (C i)) v (x i)
  have hlaw := kick_law C i
  have hi := hlaw.integrable_comp h.1
  have ht := integral_mono ((integrable_const k).add hi) (hf.integrable x C)
    (fun w => hl (x+kick C w))
  simp only [Pi.add_apply,integral_add (integrable_const _) hi,integral_const,
    probReal_univ,one_smul,hlaw.integral_comp h.1.aestronglyMeasurable,h.2] at ht
  exact ht.trans (hf.jensen C x m)

end
end OddSpin.HJ

