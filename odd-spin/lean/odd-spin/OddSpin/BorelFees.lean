module
public import OddSpin.BorelRows

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! # Signed site expectation before Poisson averaging -/
open Kernel
variable {n : ℕ} {a : ℝ} {ms : List ℝ}

def fee (a : ℝ) (x : Nested (mesh ms)) (n : ℕ) :=
  signs (fun e : Fin n → Bool => quoteN (narrow (costAt a e)) (0::ms) (fun _ => x))

lemma fee_cont (ha : Tiny a) (n : ℕ) :
    Continuous (fun x : Nested (mesh ms) => fee a x n) := by
  refine continuous_finsetSum _ fun e _ => continuous_const.mul ?_
  exact (quote_cont (costAt_cont ha e) (0::ms)).comp (continuous_pi fun _ => continuous_id)

lemma degreeValue_eq (X : Literal.Trial) {x : Nested (mesh X.levels)}
    (h : Represents (0::X.levels) X.spin x) (ha : Tiny a) (k n : ℕ) :
    degreeValue X k a n = fee a (multiply k x) n := by
  refine Finset.sum_congr rfl fun e _ => congrArg (fun r => fair n e * r) ?_
  dsimp only
  rw [←many_logs (fun _ => multiply_law X h k) (costAt_cont ha e),
    log_cascade (X.ladder.ordered le_rfl)]
  rfl

lemma average_two (P : Roots ms) (f g : Hier ms → ℝ) :
    P.avg (fun x => (f x + g x)/2) = (P.avg f + P.avg g)/2 := by
  simp only [Law.avg,mul_div_assoc',mul_add]
  rw [←Finset.sum_div,Finset.sum_add_distrib]

lemma sign_add (ha : Tiny a) (y : Layer.Mark ms) (b : Bool) (e : Fin n → Bool)
    (g : Hier ms → ℝ) :
    Law.avg (X:=Hier ms) (row ha (0::ms) (push b e) (fun _ => y)) g =
      Law.avg (X:=Hier ms) (row ha (0::ms) e (fun _ => y)) (fun w =>
        Law.avg (X:=Hier ms) (signedField ha b (ms:=0::ms) y) (fun v => g (fuse ms w v))) := by
  rw [row,push_head,fuse_comm,fuse,Law.bind₂_avg]
  simp only [push_tail]

lemma signs_row (ha : Tiny a) (y : Layer.Mark ms) (n : ℕ) (g : Hier ms → ℝ) :
    signs (fun e : Fin n → Bool => Law.avg (X:=Hier ms) (row ha (0::ms) e (fun _ => y)) g) =
      (copiesOf ha y n).avg g := by
  induction n generalizing g with
  | zero => simp [signs,row,OneStep.fair,OneStep.weight,copiesOf,copies]
  | succ n ih =>
    rw [signs_push]
    simp only [sign_add,ih]
    rw [←average_two]
    have hf : signedField ha false (ms:=0::ms) y = plus ha y := by
      simp only [signedField,sign,mul_one,plus]
    have ht : signedField ha true (ms:=0::ms) y = minus ha y := by
      simp only [signedField,sign,mul_neg_one,minus]
    simp only [hf,ht,←packet_avg]
    conv_rhs => rw [copiesOf,copies,fuse,Law.bind₂_avg]
    rfl

lemma fee_atomic (ha : Tiny a) (y : Layer.Mark ms) (n : ℕ) :
    fee a (injectMark y) n = revenue (copiesOf ha y n) := by
  rw [revenue,←signs_row]
  refine congrArg signs (funext fun e => ?_)
  have he := price_row ha e (ms:=0::ms) (fun _ => y)
  rw [price,free,ite_eq_left rfl] at he
  exact he.symm


end
end OddSpin.Literal
