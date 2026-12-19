module
public import OddSpin.ProductIntegral

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Test functions for the two spin weights

The conditional average of a function G of the up and down products
obeys the same recursion for a finite law and for a Borel law.
-/
open Set OneStep
variable {n : ℕ} {a m : ℝ} {G : ℝ × ℝ → ℝ}

def extendPair (G : ℝ × ℝ → ℝ) (r : ℝ) (w : ℝ × ℝ) :=
  (G (w.1*(1+r),w.2*(1-r)) + G (w.1*(1-r),w.2*(1+r)))/2

def scaleVec (a : ℝ) (s : Fin n → Val) : Fin n → ℝ := fun i => a*(s i).val

def bundlePair (a : ℝ) (s : Fin n → Val) (b : Fin n → Bool) :=
  (up (scaleVec a s) b,down (scaleVec a s) b)

def toll (a : ℝ) (G : ℝ × ℝ → ℝ) (s : Fin n → Val) :=
  ∑ b, fair n b * G (bundlePair a s b)

def charge (a : ℝ) (G : ℝ × ℝ → ℝ) (w : Fin n → Child) :=
  ∫ s, toll a G s ∂(ProbabilityMeasure.pi w).toMeasure

def shiftPair (a : ℝ) (q : Child) (G : ℝ × ℝ → ℝ) (w : ℝ × ℝ) :=
  ∫ r, extendPair G (a*r.val) w ∂q.toMeasure

lemma toll_cont (a : ℝ) (hG : Continuous G) (n : ℕ) : Continuous (toll (n:=n) a G) := by
  unfold toll bundlePair scaleVec OneStep.up down
  fun_prop

lemma charge_cont (a : ℝ) (hG : Continuous G) (n : ℕ) : Continuous (charge (n:=n) a G) :=
  (ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,toll_cont a hG n⟩ : C(Fin n → Val,ℝ))).comp ProbabilityMeasure.continuous_pi

lemma toll_push (a : ℝ) (G : ℝ × ℝ → ℝ) (x : Val) (s : Fin n → Val) :
    toll a G (push x s) = toll a (extendPair G (a*x.val)) s := by
  unfold toll
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp
    (fun b => fair (n+1) b * G (bundlePair a (push x s) b)),Fintype.sum_prod_type]
  change (∑ e : Bool, ∑ b : Fin n → Bool,
    fair (n+1) (push e b) * G (bundlePair a (push x s) (push e b))) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have hw (e : Bool) : fair (n+1) (push e b) = 1/2 * fair n b := by
    unfold fair OneStep.weight
    rw [Fin.prod_univ_succ]; simp
  have he (e : Bool) : bundlePair a (push x s) (push e b) =
      ((bundlePair a s b).1*(1+sign e*(a*x.val)),(bundlePair a s b).2*(1-sign e*(a*x.val))) := by
    unfold bundlePair OneStep.up down scaleVec
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp only [push_head,push_tail,mul_comm]
  simp only [Fintype.sum_bool,hw,he,extendPair,sign,one_mul,neg_one_mul,←sub_eq_add_neg,sub_neg_eq_add]
  ring

lemma charge_push (a : ℝ) (hG : Continuous G) (q : Child) (w : Fin n → Child) :
    charge a G (push q w) = charge a (shiftPair a q G) w := by
  have he : (fun i => (push q w i).toMeasure) = push q.toMeasure (fun i => (w i).toMeasure) := by
    funext i;cases i using Fin.cases <;> simp
  rw [charge,ProbabilityMeasure.toMeasure_pi,he,int_tail _ _ (toll_cont a hG _),
    charge,ProbabilityMeasure.toMeasure_pi]
  apply integral_congr_ae
  filter_upwards with s
  simp_rw [fun x => toll_push a G x s]
  unfold toll shiftPair
  rw [integral_finsetSum _ (fun b _ => cont_int (by unfold extendPair;fun_prop))]
  simp only [integral_const_mul]

def terminalPower (m : ℝ) (w : ℝ × ℝ) := ((w.1+w.2)/2)^m

lemma terminal_cont (hm : 0 ≤ m) : Continuous (terminalPower m) := by
  unfold terminalPower;fun_prop (disch:=exact hm)

lemma charge_mem (h : OneStep.Small a m) (w : Fin n → Child) :
    charge a (terminalPower m) w ∈ Icc (lower n) (upper n) := by
  apply int_mem _ (toll_cont a (terminal_cont h.interior.le) n).measurable
  intro s
  refine ⟨?_,?_⟩
  · have hh := Finset.sum_le_sum (s:=Finset.univ) fun b _ =>
      mul_le_mul_of_nonneg_left (bounds_values h (x:=scaleVec a s)
        (fun i => h.scaled (abs_le.mpr (s i).prop)) b).1.1 (fair_nn b)
    rw [← Finset.sum_mul,fair_sum,one_mul] at hh
    exact hh
  · have hh := Finset.sum_le_sum (s:=Finset.univ) fun b _ =>
      mul_le_mul_of_nonneg_left (bounds_values h (x:=scaleVec a s)
        (fun i => h.scaled (abs_le.mpr (s i).prop)) b).1.2 (fair_nn b)
    rw [← Finset.sum_mul,fair_sum,one_mul] at hh
    exact hh


end
end OddSpin.Layer
