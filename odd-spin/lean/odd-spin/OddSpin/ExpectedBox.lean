module
public import OddSpin.PacketOrder

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Averaging moment vectors over discrete disorder -/
open Moment Set
variable {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
  {H : Space} {μ : Measure X} [IsProbabilityMeasure μ] {F : X → Box H}
  {V : Box H} {a C D : ℝ}

def expected (μ : Measure X) (F : X → Box H) : Box H :=
  fun i t => ∫ n, F n i t ∂μ

lemma expected_bdd (μ : Measure X) [IsProbabilityMeasure μ] (h : ∀ n, Bdd (F n) C) :
    Bdd (expected μ F) C where
  meas i := by
    have h₁ : Measurable (Function.uncurry (fun t n => F n i t)) :=
      measurable_from_prod_countable_left (fun n => (h n).meas i)
    exact h₁.stronglyMeasurable.integral_prod_right.measurable
  bd i t := Replica.avg_bdd (fun n => (h n).bd i t)

omit [MeasurableSingletonClass X] [Countable X] in
lemma expected_raw {U : X → Box forest} (μ : Measure X) (n : ℕ) (T : Shape) :
    Tree.raw (expected μ U) n T = ∫ i, Tree.raw (U i) n T ∂μ := rfl

lemma discrete_swap {Y : Type} [MeasurableSpace Y] (μ : Measure X)
    [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {f : X → Y → ℝ} (h : ∀ n, Measurable (f n)) (b : ∀ n t, |f n t| ≤ C) :
    (∫ n, ∫ t, f n t ∂ν ∂μ) = ∫ t, ∫ n, f n t ∂μ ∂ν :=
  integral_integral_swap (Replica.bounded (measurable_from_prod_countable_right h)
    fun x => b x.1 x.2)

lemma expected_slot (μ : Measure X) [IsProbabilityMeasure μ] (h : ∀ n, Bdd (F n) C)
    (hv : Bdd V D) (i : ℕ) :
    slotProd (expected μ F) V i = ∫ n, slotProd (F n) V i ∂μ := by
  simp only [slotProd,expected,←integral_mul_const]
  exact (discrete_swap μ (axis H i).law (f:=fun n t => F n i t * V i t)
    (fun n => ((h n).prod hv).meas i) (fun n => ((h n).prod hv).bd i)).symm

lemma expected_dot (μ : Measure X) [IsProbabilityMeasure μ] (h : ∀ n, Bdd (F n) C)
    (hv : Bdd V D) (ha : a ∈ Ioo (0:ℝ) 1) :
    dot a (expected μ F) V = ∫ n, dot a (F n) V ∂μ := by
  refine (dot_sum ha (expected_bdd μ h) hv).hasSum.unique ?_
  have hp : HasSum (fun i => ∫ n, Moment.weight a i * slotProd (F n) V i ∂μ)
      (∫ n, dot a (F n) V ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (F:=fun i n => Moment.weight a i * slotProd (F n) V i)
      (fun i _ => Moment.weight a i*(C*D)) (fun _ => .of_discrete) ?_
      (Eventually.of_forall (fun _ => (summable_weight ha).mul_right _)) (integrable_const _)
      (Eventually.of_forall (fun n => (dot_sum ha (h n) hv).hasSum))
    intro i
    apply Eventually.of_forall
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg a i)]
    exact mul_le_mul_of_nonneg_left
      (Replica.avg_bdd (ν:=(axis H i).law) (((h n).prod hv).bd i)) (weight_nonneg a i)
  exact hp.congr_fun (by intro i; rw [integral_const_mul,expected_slot μ h hv])

lemma expected_sub (μ : Measure X) [IsProbabilityMeasure μ] {G : X → Box H}
    (h : ∀ n, Bdd (F n) C) (g : ∀ n, Bdd (G n) D) :
    expected μ (fun n => F n - G n) = expected μ F - expected μ G := by
  funext i t
  exact integral_sub (Replica.bounded .of_discrete (fun n => (h n).bd i t))
    (Replica.bounded .of_discrete (fun n => (g n).bd i t))

lemma expected_pairU (μ : Measure X) [IsProbabilityMeasure μ] {U : X → Box forest}
    {k : ℕ} {v : Shape → ℝ} (hv : Test v) (h : ∀ n, Bdd (U n) C) :
    pairU k v (Tree.raw (expected μ U) k) = ∫ n, pairU k v (Tree.raw (U n) k) ∂μ := by
  simp only [pairU,expected_raw,←integral_const_mul]
  obtain ⟨he,d,hd⟩ := hv
  refine (discrete_swap μ (Tree.law k) (f:=fun n t => v t * Tree.raw (U n) k t)
    (C:=d*C) (fun n => he.mul (raw_test (h n) _).1) ?_).symm
  intro n t
  rw [abs_mul]
  exact mul_le_mul (hd t) (show |Tree.raw (U n) k t| ≤ C from (h n).bd _ _) (abs_nonneg _) ((abs_nonneg (v t)).trans (hd t))


end
end OddSpin.Layer
