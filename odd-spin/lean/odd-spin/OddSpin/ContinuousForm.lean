module
public import OddSpin.ThermalTests

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Continuity of the leading form at a moving intermediate mark -/
open Set Moment

structure MeanLimit {X : Type} [MeasurableSpace X] (μ : Measure X)
    (u : ℕ → X → ℝ) (x : X → ℝ) : Prop where
  each : ∀ n, Test (u n)
  last : Test x
  uniform : ∃ C, ∀ n t, |u n t| ≤ C
  tends : Tendsto (fun n => ∫ t, |u n t - x t| ∂μ) atTop (𝓝 0)

namespace MeanLimit
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {u v : ℕ → X → ℝ} {x y : X → ℝ}

lemma fixed (μ : Measure X) (hx : Test x) : MeanLimit μ (fun _ => x) x :=
  ⟨fun _ => hx,hx,hx.bd.imp (fun _ h _ => h),by simp⟩

lemma int (hu : MeanLimit μ u x) :
    Tendsto (fun n => ∫ t, u n t ∂μ) atTop (𝓝 (∫ t, x t ∂μ)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hu.tends
  rw [Real.dist_eq,←integral_sub ((hu.each n).int _) (hu.last.int _)]
  exact abs_integral_le_integral_abs

omit [IsProbabilityMeasure μ] in
lemma along {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {f : Y → X}
    (hu : MeanLimit μ u x) (hf : MeasurePreserving f ν μ) :
    MeanLimit ν (fun n t => u n (f t)) (fun t => x (f t)) := by
  obtain ⟨C,hb⟩ := hu.uniform
  refine ⟨fun i => (hu.each i).comp hf.measurable,hu.last.comp hf.measurable,
    ⟨C,fun i t => hb i _⟩,hu.tends.congr' (Eventually.of_forall fun n => ?_)⟩
  rw [←hf.map_eq]
  exact integral_map hf.measurable.aemeasurable
    (((hu.each n).sub' hu.last).abs.meas.aestronglyMeasurable)

lemma sub (hu : MeanLimit μ u x) (hv : MeanLimit μ v y) :
    MeanLimit μ (fun n t => u n t-v n t) (fun t => x t - y t) := by
  obtain ⟨A,ha⟩ := hu.uniform
  obtain ⟨B,hb⟩ := hv.uniform
  have h := hu.tends.add hv.tends
  rw [zero_add] at h
  refine ⟨fun n => (hu.each n).sub' (hv.each n),hu.last.sub' hv.last,
    ⟨A+B,fun n t => (abs_sub _ _).trans (add_le_add (ha n t) (hb n t))⟩,
    squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) (fun n => ?_) h⟩
  have hi := ((hu.each n).sub' hu.last).abs.int μ
  have hj := ((hv.each n).sub' hv.last).abs.int μ
  rw [←integral_add hi hj]
  refine integral_mono ((((hu.each n).sub' (hv.each n)).sub'
    (hu.last.sub' hv.last)).abs.int μ) (hi.add hj) fun t => ?_
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

lemma mul (hu : MeanLimit μ u x) (hv : MeanLimit μ v y) :
    MeanLimit μ (fun n t => u n t*v n t) (fun t => x t * y t) := by
  obtain ⟨A,ha⟩ := hu.uniform
  obtain ⟨B,hb⟩ := hv.uniform
  obtain ⟨C,hc⟩ := hu.last.bd
  have h := (hu.tends.mul_const B).add (hv.tends.const_mul C)
  simp only [mul_zero,zero_mul,zero_add] at h
  refine ⟨fun n => (hu.each n).mul (hv.each n),hu.last.mul hv.last,
    ⟨A*B,fun n t => (abs_mul ..).trans_le (mul_le_mul (ha n t) (hb n t)
      (abs_nonneg _) ((abs_nonneg _).trans (ha n t)))⟩,
    squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) (fun n => ?_) h⟩
  have hi := (((hu.each n).sub' hu.last).abs.int μ).mul_const B
  have hj := (((hv.each n).sub' hv.last).abs.int μ).const_mul C
  rw [←integral_const_mul,←integral_mul_const,←integral_add hi hj]
  refine integral_mono ((((hu.each n).mul (hv.each n)).sub'
    (hu.last.mul hv.last)).abs.int μ) (hi.add hj) fun t => ?_
  apply (abs_sub_le _ (x t*v n t) _).trans
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hb n t) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hc t) (abs_nonneg _))

end MeanLimit

variable {x y z w : Box forest} {u v r : ℕ → Box forest} {b : ℝ}

lemma pair_limit (hu : ∀ n, Cube (u n)) (hx : Cube x) (h : Approaches u x) :
    MeanLimit Replica.unit (fun n => Moment.pair (u n)) (Moment.pair x) :=
  ⟨fun n => pair_test (hu n),pair_test hx,⟨1,fun n => (hu n).pair_bd⟩,h 0⟩

theorem leading_limit (hu : ∀ n, Cube (u n)) (hv : ∀ n, Cube (v n)) (hr : ∀ n, Cube (r n))
    (hx : Cube x) (hy : Cube y) (hz : Cube z) (hw : Bdd w b)
    (h : Approaches u x) (g : Approaches v y) (j : Approaches r z) :
    Tendsto (fun n => leadingTerm (r n) (u n - v n) w) atTop (𝓝 (leadingTerm z (x-y) w)) := by
  have h₁ := (pair_limit hu hx h).sub (pair_limit hv hy g)
  have h₂ := pair_limit hr hz j
  have h₃ : MeanLimit (law 4) (fun n => Tree.raw (r n) 4) (Tree.raw z 4) := by
    refine ⟨fun n => raw_test (hr n) _,raw_test hz _,⟨1,fun n => raw_bd (hr n) _⟩,
      (j 1).congr' (Eventually.of_forall fun n => raw_dist (hr n) hz 1)⟩
  have h₄ := MeanLimit.fixed Replica.unit (pair_test hw)
  exact (((h₁.mul h₄).int).sub ((((h₂.along (marginal (i:=0) (j:=2) (n:=3) (by decide)
    (by decide) (by decide))).mul (h₁.along (marginal (i:=1) (j:=2) (by decide) (by decide)
    (by decide)))).mul (h₄.along (marginal (i:=0) (j:=1) (by decide) (by decide) (by decide)))).int.const_mul 4)).add
    (((h₃.mul (h₁.along (marginal (i:=2) (j:=3) (by decide) (by decide) (by decide)))).mul
      (h₄.along (marginal (i:=0) (j:=1) (by decide) (by decide) (by decide)))).int.const_mul 3)


end
end OddSpin.Layer
