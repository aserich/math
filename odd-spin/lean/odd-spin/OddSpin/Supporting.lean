module
public import OddSpin.AveragedLinear

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Contact with the tangent plane of the Poisson star -/

open Set Moment
open Join (Rates Counts pressure cutRate jump left right curve drift)
open scoped NNReal
variable {ms : List ℝ} {a c t : ℝ}

lemma zero_support {g : ℝ → ℝ} {v : ℝ} (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hg' : HasDerivWithinAt g v (Icc 0 1) 0) (ht : t ∈ Icc (0:ℝ) 1) :
    g t ≤ g 0 + t*v := by
  rcases ht.1.eq_or_lt with h|h
  · simp [←h]
  have sl : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 v) := by
    apply (hasDerivWithinAt_iff_tendsto_slope.mp hg').mono_left
    apply nhdsWithin_le_of_mem
    filter_upwards [self_mem_nhdsWithin, Icc_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with z hz hze
    exact ⟨hze,ne_of_gt hz⟩
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_const_nhds.add (tendsto_const_nhds.mul
      sl))
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds h).filter_mono nhdsWithin_le_nhds] with u hu hu'
  have hu₀ : 0 < u := hu
  change g t ≤ g 0 + t*slope g 0 u
  rw [slope_def_field,sub_zero]
  have H := Join.secant_le hg (left_mem_Icc.mpr zero_le_one) ht h hu₀.le hu'.le
  field_simp
  linarith

lemma grad_mid (ho : ordered ms) (hc : 0≤c) (ha : Tiny a) (y z : Mark ms) (t : ℝ) :
    drift (intensity c a) (intensity c a) (profits ha ha y z) t =
      -(c/2)*dot a (middle (Join.rates (intensity c a) t) ha ha y z) (vec z - vec y) := by
  let r := Join.rates (intensity c a) t
  let F := profits ha ha y z
  let X := fun n => vec (posterior (bags ha ha y z n))
  have hF := profits_lips ho ha ha y z
  rw [drift,←mul_sub]
  change (intensity c a:ℝ)*(pressure (jump right F) r - pressure (jump left F) r) =
    _ * dot a (expected (Join.law r) X) _
  rw [expected_dot _ (fun _ => vec_cube _) ((vec_cube z).sub (vec_cube y)) ha.open,
      pressure,pressure,←integral_sub (hF.jump_int _ _) (hF.jump_int _ _),
      ←integral_const_mul,←integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun n => ?_)
  have hp := ha.1
  dsimp only
  rw [dot_comm, dot_sub ha.open (vec_cube _) (vec_cube _) (vec_cube _),dot_comm a (vec z),dot_comm a (vec y)]
  simp only [jump,profits,bags_next,bags_next',revenue_add,
    insert_log _ _ (levels_of_ordered ho) ha,rate_eq hc]
  field_simp
  ring

lemma curve_first (c : ℝ) (ha : Tiny a) (y z : Mark ms) :
    curve (intensity c a) (intensity c a) (profits ha ha y z) 0 = value c ha y := by
  simp only [curve,cutRate,sub_zero,Real.toNNReal_one,mul_one,Real.toNNReal_zero,mul_zero,exp_left]
  simp only [profits,bags_left,value]

lemma curve_last (c : ℝ) (ha : Tiny a) (y z : Mark ms) :
    curve (intensity c a) (intensity c a) (profits ha ha y z) 1 = value c ha z := by
  simp only [curve,cutRate,sub_self,Real.toNNReal_one,mul_one,Real.toNNReal_zero,mul_zero,exp_right]
  simp only [profits,bags_right,value]

lemma support (ho : ordered ms) (hc : 0≤c) (ha : Tiny a) (y z : Mark ms)
    (ht : t ∈ Icc (0:ℝ) 1) :
    curve (intensity c a) (intensity c a) (profits ha ha y z) t ≤
      value c ha y - t*(c/2*dot a (reply c ha y) (vec z - vec y)) := by
  have h := zero_support (profits_concave ho ha y z (intensity c a))
    ((profits_lips ho ha ha y z).deriv _ _ (left_mem_Icc.mpr zero_le_one)) ht
  have he : Join.rates (intensity c a) 0 = (intensity c a,0) := by simp [Join.rates]
  rw [grad_mid ho hc,he,middle_left,curve_first] at h
  simpa [sub_eq_add_neg] using h

lemma support_end (ho : ordered ms) (hc : 0≤c) (ha : Tiny a) (y z : Mark ms) :
    value c ha z ≤ value c ha y - c/2 * dot a (reply c ha y) (vec z - vec y) := by
  have h := support ho hc ha y z (right_mem_Icc.mpr zero_le_one)
  rwa [curve_last,one_mul] at h


end
end OddSpin.Layer
