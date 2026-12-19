module
public import OddSpin.Translated

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Linear response for the Poisson star -/
open Moment Set
variable {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
  {Y : Type} [MeasurableSpace Y] {ms : List ℝ} {a b c d C : ℝ}
  {w u : Box forest} {V : X → Box forest}

lemma mix_mul (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] {f : X → Y → ℝ} {g h : Y → ℝ}
    (hf : ∀ i, Measurable (f i)) (hb : ∀ i t, |f i t| ≤ 1)
    (hg : Test g) (hh : Test h) :
    (∫ t, (∫ i, f i t ∂μ)*g t*h t ∂ν) = ∫ i, ∫ t, f i t*g t*h t ∂ν ∂μ := by
  obtain ⟨em,r,er⟩ := hg
  obtain ⟨en,s,es⟩ := hh
  simp_rw [←integral_mul_const]
  exact (discrete_swap μ ν (f:=fun i t => f i t*g t*h t)
    (fun i => ((hf i).mul em).mul en)
    (C:=r*s) (fun i t => by
      rw [abs_mul,abs_mul]
      have hr := (abs_nonneg _).trans (er t)
      have hz := mul_le_mul (hb i t) (er t) (abs_nonneg _) zero_le_one
      rw [one_mul] at hz
      exact mul_le_mul hz (es t) (abs_nonneg _) hr)).symm

lemma triple_bound (ν : Measure Y) [IsProbabilityMeasure ν] {f g h : Y → ℝ}
    (hf : ∀ t, |f t| ≤ 1) (hg : ∀ t, |g t| ≤ b) (hh : ∀ t, |h t| ≤ d) :
    |∫ t, f t*g t*h t ∂ν| ≤ b*d := by
  refine Replica.avg_bdd (fun t => ?_)
  rw [abs_mul,abs_mul]
  simpa using mul_le_mul (mul_le_mul (hf t) (hg t) (abs_nonneg _)
    ((abs_nonneg _).trans (hf t))) (hh t) (abs_nonneg _)
    (mul_nonneg (show (0:ℝ) ≤ 1 by norm_num) ((abs_nonneg _).trans (hg t)))

lemma three_bound {r : Box forest} (hr : Cube r) (hu : Bdd u b) (hw : Bdd w d) :
    |three (pair r) (pair u) (pair w)| ≤ b*d :=
  triple_bound (Tree.law 3) (f:=fun T => pair r (T 0 2)) (g:=fun T => pair u (T 1 2))
    (h:=fun T => pair w (T 0 1)) (fun _ => hr.pair_bd _) (fun _ => hu.pair_bd _) (fun _ => hw.pair_bd _)

lemma four_bound {r : Box forest} (hr : Cube r) (hu : Bdd u b) (hw : Bdd w d) :
    |four (Tree.raw r 4) (pair u) (pair w)| ≤ b*d :=
  triple_bound (Tree.law 4) (f:=Tree.raw r 4) (g:=fun T => pair u (T 2 3))
    (h:=fun T => pair w (T 0 1)) (fun _ => hr.bd _ _) (fun _ => hu.pair_bd _) (fun _ => hw.pair_bd _)

lemma mean_leading (μ : Measure X) [IsProbabilityMeasure μ] (h : ∀ i, Cube (V i))
    (hu : Bdd u b) (hw : Bdd w d) :
    Integrable (fun i => leadingTerm (V i) u w) μ ∧
    leadingTerm (expected μ V) u w = ∫ i, leadingTerm (V i) u w ∂μ := by
  have h₃ : Integrable (fun i => three (pair (V i)) (pair u) (pair w)) μ :=
    Replica.bounded .of_discrete (fun i => three_bound (h i) hu hw)
  have h₄ : Integrable (fun i => four (Tree.raw (V i) 4) (pair u) (pair w)) μ :=
    Replica.bounded .of_discrete (fun i => four_bound (h i) hu hw)
  have h₀ : Integrable (fun i => slotProd u w 0 - 4 * three (pair (V i)) (pair u) (pair w)) μ := (integrable_const (slotProd u w 0) (μ:=μ)).sub (h₃.const_mul (4:ℝ))
  refine ⟨h₀.add (h₄.const_mul (3:ℝ)),?_⟩
  unfold leadingTerm
  rw [integral_add h₀ (h₄.const_mul (3:ℝ)), integral_sub (integrable_const _) (h₃.const_mul (4:ℝ)),
    integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul]
  have he₃ := mix_mul μ (Tree.law 3) (f:=fun n T => pair (V n) (T 0 2))
    (fun n => (h n).pair_meas.comp (by fun_prop)) (fun n T => (h n).pair_bd _)
    ((pair_test hu).comp (u:=fun T : Shape => T 1 2) (by fun_prop)) (front_test (pair_test hw))
  have he₄ := mix_mul μ (Tree.law 4) (f:=fun n => Tree.raw (V n) 4)
    (fun n => (raw_test (h n) _).meas) (fun n _ => (h n).bd _ _)
    ((pair_test hu).comp (u:=fun T : Shape => T 2 3) (by fun_prop)) (front_test (pair_test hw))
  exact congrArg₂ (fun x y : ℝ => slotProd u w 0 - 4*x + 3*y) he₃ he₄



lemma mean_error {μ : Measure X} [IsProbabilityMeasure μ] {f g : X → ℝ}
    (hi : Integrable g μ) (h : ∀ i, |f i - g i| ≤ C) :
    |(∫ i, f i ∂μ) - ∫ i, g i ∂μ| ≤ C := by
  have hh : Integrable (fun i => f i - g i) μ := Replica.bounded .of_discrete h
  have hf : Integrable f μ := by simpa [Pi.add_def] using hh.add hi
  rw [←integral_sub hf hi]
  exact Replica.avg_bdd h

theorem poisson_response (ho : ordered ms) (hc : 0≤c) (ha : Tiny a)
    (y z : Mark ms) (hw : Bdd w b) :
    ∃ t ∈ Ioo (0:ℝ) 1, |dot a (reply c ha z - reply c ha y) w -
      c * leadingTerm (middle (Join.rates (intensity c a) t) ha ha y z)
        (vec z-vec y) w| ≤ c*(73728*a)*size a (vec z - vec y)*size a w := by
  obtain ⟨t,ht,h⟩ := response_mvt hc ha y z hw
  refine ⟨t,ht,?_⟩
  obtain ⟨hi,he⟩ := mean_leading (Join.law (Join.rates (intensity c a) t))
    (V:=fun n => vec (posterior (bags ha ha y z n))) (fun _ => vec_cube _)
    ((vec_cube z).sub (vec_cube y)) hw
  rw [h,middle,he,←integral_const_mul]
  apply mean_error (hi.const_mul _)
  intro i
  rw [← mul_sub,abs_mul,abs_of_nonneg hc]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (uniform_hessian (posterior (bags ha ha y z i)) y z (levels_of_ordered ho) ha hw) hc

end
end OddSpin.Layer
