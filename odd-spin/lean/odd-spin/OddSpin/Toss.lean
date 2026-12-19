module
public import OddSpin.UniformMark

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! Tensorization of the conditional sampling identity. -/
variable {n : ℕ}

def toss (x q : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ) :=
  ∑ e, OneStep.weight q e * g (fun i => sign (e i) * x i)

@[fun_prop] lemma measurable_push {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {r : B → A} {v : B → Fin n → A} (hr : Measurable r) (hv : Measurable v) :
    Measurable (fun i => push (r i) (v i)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  cases i using Fin.cases with
  | zero => simp only [push_head];exact hr
  | succ i => simp only [push_tail];exact (measurable_pi_apply i).comp hv

lemma toss_push (x q : Fin n → ℝ) (u v : ℝ) (g : (Fin (n+1) → ℝ) → ℝ) :
    toss (push u x) (push v q) g = toss x q
      (fun r => mix v (g (push u r)) (g (push (-u) r))) := by
  let E := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  have he (r : Bool) (e : Fin n → Bool) : E (r,e) = push r e := rfl
  have hw (r : Bool) (e : Fin n → Bool) :
      OneStep.weight (push v q) (push r e) = (1 + sign r*v)/2 * OneStep.weight q e := by
    unfold OneStep.weight
    rw [Fin.prod_univ_succ]
    simp
  have hh (r : Bool) (e : Fin n → Bool) :
      (fun i => sign (push r e i) * push u x i) =
      push (sign r*u) (fun i => sign (e i) * x i) := by
    funext i;cases i using Fin.cases <;> simp
  unfold toss
  rw [←E.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => by
    simp only [Fintype.sum_bool,he,hw,hh]
    simp only [sign,neg_mul,one_mul,mix];ring

@[fun_prop] lemma toss_meas {A : Type} [MeasurableSpace A] {x q : A → Fin n → ℝ}
    {g : (Fin n → ℝ) → ℝ} (hx : Measurable x) (hq : Measurable q) (hg : Measurable g) :
    Measurable (fun i => toss (x i) (q i) g) := by
  unfold toss OneStep.weight
  fun_prop

lemma toss_bound {x q : Fin n → ℝ} {g : (Fin n → ℝ) → ℝ} {C : ℝ}
    (hx : ∀ i, |x i| ≤ 1) (hq : ∀ i, |q i| ≤ 1)
    (hC : ∀ y, (∀ i, |y i| ≤ 1) → |g y| ≤ C) :
    |toss x q g| ≤ C :=
  abs_le.mpr (convex_mem (OneStep.weight_nn hq) (OneStep.weight_sum q)
    (fun e => abs_le.mp (hC _ fun i => by simpa [abs_mul] using hx i)))

lemma push_bound {u : ℝ} {x : Fin n → ℝ} (hu : |u| ≤ 1) (hx : ∀ i, |x i| ≤ 1)
    (i) : |push u x i| ≤ 1 := by cases i using Fin.cases <;> simp [hu,hx]

lemma mix_bound {t u v C : ℝ} (ht : |t| ≤ 1) (hu : |u| ≤ C) (hv : |v| ≤ C) :
    |mix t u v| ≤ C := abs_le.mpr (mix_mem ht (abs_le.mp hu) (abs_le.mp hv))

lemma split_int {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {g : (Fin (n+1) → A) → ℝ} :
    (∫ x, g x ∂Measure.pi (fun _ => μ)) =
      ∫ x : A × (Fin n → A), g (push x.1 x.2)
        ∂μ.prod (Measure.pi (fun _ => μ)) := by
  let k (x : A × (Fin n → A)) := g (push x.1 x.2)
  have he := (measurePreserving_piFinSuccAbove (α:=fun _ => A) (fun _ => μ) 0).integral_comp' k
  have hh (x : Fin (n+1) → A) :
      k ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) 0) x) = g x := by
    apply congrArg g
    change push (x 0) (fun i => x ((0:Fin (n+1)).succAbove i)) = x
    funext i;cases i using Fin.cases <;> simp
  simp only [hh] at he
  exact he

end
end OddSpin.Literal
