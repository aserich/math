module
public import OddSpin.UniformMetric

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # A second order estimate for one branching event

A product of conditional means changes by at most a sum of conditional
variances when its factors start sharing one extra draw.
-/

variable {X I : Type} {μ : Law X} {f g : X → ℝ} {S : Finset I}

lemma avg_abs (μ : Law X) (h : ∀ x, |f x| ≤ g x) : |μ.avg f| ≤ μ.avg g := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [abs_mul,abs_of_pos (μ.pos i)]
  exact mul_le_mul_of_nonneg_left (h _) (μ.pos i).le

lemma product_unit {v : I → ℝ} (hv : ∀ i ∈ S, |v i| ≤ 1) :
    |∏ i ∈ S, v i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) hv

lemma product_gap {v w : I → ℝ} (hv : ∀ i ∈ S, |v i| ≤ 1)
    (hw : ∀ i ∈ S, |w i| ≤ 1) :
    |(∏ i ∈ S, v i) - ∏ i ∈ S, w i| ≤ ∑ i ∈ S, |v i-w i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have h := hv i (Finset.mem_insert_self ..)
    have a : ∀ j ∈ S, |v j| ≤ 1 := fun j hj => hv _ (Finset.mem_insert_of_mem hj)
    have b : ∀ j ∈ S, |w j| ≤ 1 := fun j hj => hw _ (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    apply (abs_sub_le _ (v i * ∏ j ∈ S, w j) _).trans
    rw [←mul_sub,←sub_mul,abs_mul,abs_mul,add_comm]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (product_unit b))
      ((mul_le_of_le_one_left (abs_nonneg _) h).trans (ih a b))

def variance (μ : Law X) (f : X → ℝ) := μ.avg (fun x => (f x-μ.avg f)^2)

lemma var_nn (μ : Law X) (f : X → ℝ) : 0 ≤ variance μ f :=
  (μ.const 0).symm.le.trans (μ.mono fun _ => sq_nonneg _)

lemma variance_eq (μ : Law X) (f : X → ℝ) :
    variance μ f = μ.avg (fun x => f x ^ 2) - (μ.avg f)^2 := by
  unfold variance
  simp_rw [show ∀ x, (f x-μ.avg f)^2 = f x^2 - (2*μ.avg f)*f x + (μ.avg f)^2 by
    intro; ring]
  rw [Law.add,Law.sub,Law.scale,Law.const]
  ring

lemma centered_product (μ : Law X) (v : I → X → ℝ)
    (hv : ∀ i ∈ S, ∀ x, |v i x| ≤ 1) (f : X → ℝ) :
    |μ.avg (fun x => f x*∏ i ∈ S, v i x) - μ.avg f * μ.avg (fun x => ∏ i ∈ S, v i x)| ≤
      ∑ i ∈ S, (variance μ f + variance μ (v i)) := by
  let c := ∏ i ∈ S, μ.avg (v i)
  rw [show μ.avg (fun x => f x*∏ i ∈ S, v i x) - μ.avg f * μ.avg (fun x => ∏ i ∈ S, v i x) =
    μ.avg (fun x => (f x-μ.avg f)*((∏ i ∈ S, v i x)-c)) from by
      simp only [mul_sub,sub_mul,Law.sub,Law.scale,mul_comm _ c,Law.const]; ring]
  simp only [variance,←Law.add,←avg_sum]
  apply avg_abs
  intro x
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (product_gap (v:=fun i => v i x)
    (fun i hi => hv i hi x) (fun i hi => avg_le μ (hv i hi))) (abs_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (|f x-μ.avg f|-|v i x-μ.avg (v i)|),
    sq_abs (f x-μ.avg f),sq_abs (v i x-μ.avg (v i)),sq_nonneg (f x-μ.avg f),
    sq_nonneg (v i x-μ.avg (v i))]

lemma jump_le (μ : Law X) (v : I → X → ℝ) (hv : ∀ i ∈ S, ∀ x, |v i x| ≤ 1) :
    |μ.avg (fun x => ∏ i ∈ S, v i x) - ∏ i ∈ S, μ.avg (v i)| ≤
      S.card * ∑ i ∈ S, variance μ (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have h := avg_le μ (hv i (Finset.mem_insert_self ..))
    have a : ∀ j ∈ S, ∀ x, |v j x| ≤ 1 := fun j hj => hv _ (Finset.mem_insert_of_mem hj)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_succ]
    apply (abs_sub_le _ (μ.avg (v i) * μ.avg (fun x => ∏ j ∈ S, v j x)) _).trans
    rw [←mul_sub,abs_mul]
    have hh := centered_product μ v a (v i)
    rw [Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul] at hh
    apply (add_le_add hh ((mul_le_of_le_one_left (abs_nonneg _) h).trans (ih a))).trans
    linarith [var_nn μ (v i)]


end
end OddSpin.Layer
