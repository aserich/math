module
public import Cycles.Policy
public import Cycles.Binary

@[expose] public section
namespace Cycles
noncomputable section
open MeasureTheory Filter Real Finset Labels
open scoped Classical

def binaryEntropy (p : ℝ) := -p * log p - (1-p) * log (1-p)

theorem bool_entropy (p : Dist Bool) : binaryEntropy (p true) = p.H := by
  have h := p.one
  rw [Fintype.sum_bool] at h
  have he : 1 - p true = p false := by linarith
  rw [binaryEntropy,he,Dist.H,Fintype.sum_bool]
  unfold negMulLog
  ring

namespace Policy
variable {I : Type} [Fintype I] [DecidableEq I]
variable (P : Policy I Bool)

def prob (w : Sample I) (i : I) := P.p w i true

def edgeTerm (d : ℝ) (w : Sample I) (i : I) :=
  binaryEntropy (P.prob w i) + P.prob w i * log d

def openBit (w : Sample I) (i : I) : ℝ := if P.output w i = true then 1 else 0

def chosen (w : Sample I) := active (P.output w)

omit [Fintype I] [DecidableEq I] in
theorem opens (w : Sample I) (i : I) :
    P.output w i = true ↔ w.2 i ≤ P.prob w i := by
  have ht : (P.p w i).tail true = P.prob w i := by
    simp [Dist.tail,Dist.E,prob]
  have he (a : Bool) : a = true ↔ true ≤ a := by cases a <;> simp
  rw [Policy.output,he,Dist.draw_event,ht]
  exact or_iff_right (by decide)

omit [DecidableEq I] in
theorem chosen_eq (w : Sample I) :
    P.chosen w = univ.filter (fun i => w.2 i ≤ P.prob w i) := by
  ext i
  simp [chosen,opens]

omit [DecidableEq I] in
theorem open_sum (w : Sample I) : ∑ i, P.openBit w i = (P.chosen w).card := by
  simp [openBit,chosen,active]

omit [Fintype I] [DecidableEq I] in
theorem meas_prob (i : I) : Measurable (fun w => P.prob w i) := P.meas _ _

omit [DecidableEq I] in
theorem int_prob (i : I) : Integrable (fun w => P.prob w i) (labels I) :=
  Integrable.of_bound (P.meas_prob i).aestronglyMeasurable 1 <|
    Eventually.of_forall fun w => by
      rw [prob,Real.norm_eq_abs,abs_of_nonneg ((P.p w i).nn _)]
      exact (P.p w i).le _

omit [DecidableEq I] in
theorem int_edge (d : ℝ) (i : I) : Integrable (fun w => P.edgeTerm d w i) (labels I) := by
  simp only [edgeTerm,prob,bool_entropy]
  exact (Dist.int_entropy _ (P.meas i)).add ((P.int_prob i).mul_const _)

omit [DecidableEq I] in
theorem int_bit (i : I) : Integrable (fun w => P.openBit w i) (labels I) :=
  P.code.integrable _ (fun y => if y i = true then 1 else 0)

theorem bit_mean (i : I) :
    ∫ w, P.openBit w i ∂labels I = ∫ w, P.prob w i ∂labels I := by
  rw [labels,integral_prod _ (P.int_bit i),integral_prod _ (P.int_prob i)]
  apply integral_congr_ae
  filter_upwards with t
  have hint : Integrable (fun u => P.openBit (t,u) i) (cube I) :=
    (P.code.comp (measurable_const (a := t) |>.prodMk measurable_id)).integrable _
      (fun y => if y i = true then 1 else 0)
  rw [← integrate_refresh i _ hint]
  apply integral_congr_ae
  filter_upwards with u
  have he (x : ℝ) : P.openBit (t,Function.update u i x) i =
      if x ≤ P.prob (t,u) i then 1 else 0 := by
    simp only [openBit,P.opens,prob,Function.update_self,P.unchanged t u i x i le_rfl]
    rfl
  simp_rw [he]
  exact uniform_test ⟨(P.p (t,u) i).nn _, (P.p (t,u) i).le _⟩

theorem edge_mean (d : ℝ) :
    ∫ w, (∑ i, P.edgeTerm d w i) ∂labels I =
    ∫ w, ((∑ i, (P.p w i).H) + log d * (P.chosen w).card) ∂labels I := by
  have hH (i : I) := Dist.int_entropy (labels I) (P.meas i)
  have hbits : Integrable (fun w => ∑ i, P.openBit w i) (labels I) :=
    integrable_finsetSum _ fun _ _ => P.int_bit _
  have he (w : Sample I) : (∑ i, P.edgeTerm d w i) =
      (∑ i, (P.p w i).H) + log d * ∑ i, P.prob w i := by
    simp only [edgeTerm,prob,bool_entropy,sum_add_distrib,← sum_mul,mul_comm (log d)]
  simp_rw [he,← open_sum]
  rw [integral_add (integrable_finsetSum _ fun i _ => hH i)
        ((integrable_finsetSum _ fun i _ => P.int_prob i).const_mul _),
      integral_add (integrable_finsetSum _ fun i _ => hH i) (hbits.const_mul _),
      integral_const_mul,integral_const_mul,
      integral_finsetSum _ (fun i _ => P.int_prob i),integral_finsetSum _ (fun i _ => P.int_bit i)]
  simp_rw [bit_mean]

end Policy
end
end Cycles
