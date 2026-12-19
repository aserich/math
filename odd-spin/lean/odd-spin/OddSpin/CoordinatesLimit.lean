module
public import OddSpin.GridMove
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Passing to the moment closure -/

open Moment Set
variable {x y z : Box forest} {u v : ℕ → Box forest} {a : ℝ}

lemma triangleAt (hx : Cube x) (hy : Cube y) (hz : Cube z) (i : ℕ) :
    distAt x z i ≤ distAt x y i + distAt y z i := by
  have hl := ((hx.int i).sub (hy.int i)).abs
  have hr := ((hy.int i).sub (hz.int i)).abs
  simp only [Pi.sub_apply] at hl hr
  rw [distAt,distAt,distAt,←integral_add hl hr]
  exact integral_mono ((hx.int i).sub (hz.int i)).abs (hl.add hr) fun _ => abs_sub_le .. 

lemma raw_dist (hx : Cube x) (hy : Cube y) (i : ℕ) :
    distAt x y i = ∫ T, |Tree.raw x (degree i) T - Tree.raw y (degree i) T| ∂law (degree i) := by
  have hp := view_law i
  rw [distAt,← hp.map_eq,integral_map (f:=fun t => |x i t-y i t|)
    hp.measurable.aemeasurable (by exact (continuous_abs.measurable.comp
      ((hx.meas i).sub (hy.meas i))).aestronglyMeasurable),raw_at,raw_at]

lemma same_of_at (hx : Cube x) (hy : Cube y) (h : ∀ i, distAt x y i = 0) :
    Same x y := by
  intro i
  have hh := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun t => abs_nonneg (x i t-y i t)) ((hx.int i).sub (hy.int i)).abs).mp (h i)
  exact hh.mono fun t ht => sub_eq_zero.mp (abs_eq_zero.mp ht)

lemma unique_limit (hu : ∀ n, Cube (u n)) (hx : Cube x) (hy : Cube y)
    (h : Approaches u x) (g : Approaches u y) : Same x y := by
  apply same_of_at hx hy
  intro i
  apply le_antisymm _ (dist_ge ..)
  have h₀ := (h i).add (g i)
  rw [zero_add] at h₀
  apply ge_of_tendsto h₀
  exact Eventually.of_forall fun n => (triangleAt hx (hu n) hy i).trans_eq (by rw [at_symm x])

lemma constant_approaches (x : Box forest) : Approaches (fun _ => x) x := by
  intro i
  simp [distAt]

lemma tendsto_at {φ : ℕ → ℕ} (h : Approaches u x) (hφ : Tendsto φ atTop atTop) :
    Approaches (u ∘ φ) x := fun i => (h i).comp hφ

lemma app_power (hu : ∀ n, Cube (u n)) (hx : Cube x) (h : Approaches u x) (k : ℕ) :
    Approaches (fun n => (u n)^k) (x^k) := by
  intro i
  exact squeeze_zero (fun _ => dist_ge ..) (fun n => dist_power (hu n) hx _ _)
    (by simpa using (h i).const_mul (k:ℝ))

lemma gap_limit (hu : ∀ n, Cube (u n)) (hv : ∀ n, Cube (v n))
    (h : ∀ i, Tendsto (fun j => distAt (u j) (v j) i) atTop (𝓝 0)) :
    Tendsto (fun j => gap (u j) (v j)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => high (u n) (v n)) atTop
      (𝓝 (∑' _ : ℕ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_right 2)
    · intro i
      simpa using (h (i+1)).const_mul ((1/4:ℝ)^i)
    refine Eventually.of_forall fun n i => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (dist_ge ..))]
    exact mul_le_mul_of_nonneg_left ((dist_bound (hu n) (hv n) _).trans (by norm_num)) (by positivity)
  simpa [gap] using (h 0).add hh

lemma approach_gap (hu : ∀ n, Cube (u n)) (hx : Cube x) (h : Approaches u x) :
    Tendsto (fun n => gap (u n) x) atTop (𝓝 0) := gap_limit hu (fun _ => hx) h

lemma via_common (hu : ∀ n, Cube (u n)) (hv : ∀ n, Cube (v n)) (hx : Cube x)
    (h : Approaches u x) (g : Approaches v x) :
    Tendsto (fun n => gap (u n) (v n)) atTop (𝓝 0) := by
  apply gap_limit hu hv
  intro i
  have hh := (h i).add (g i)
  rw [zero_add] at hh
  refine squeeze_zero (fun _ => dist_ge ..) (fun n => ?_) hh
  exact (triangleAt (hu n) hx (hv n) i).trans_eq (by rw [at_symm x])

lemma dot_limit (ha : Tiny a)
    (hu : ∀ n, Cube (u n)) (hv : ∀ n, Cube (v n)) (hx : Cube x) (hy : Cube y)
    (h : Approaches u x) (g : Approaches v y) :
    Tendsto (fun n => dot a (u n) (v n)) atTop (𝓝 (dot a x y)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hh := (approach_gap hu hx h).add (approach_gap hv hy g)
  rw [zero_add] at hh
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hh
  rw [Real.dist_eq]
  apply (abs_sub_le _ (dot a x (v n)) _).trans
  have ha' := dot_near ha (hu n) hx (hv n)
  have hb' := dot_near ha (hv n) hy hx
  rw [mul_one,dot_sub ha.open (hu n) hx (hv n)] at ha'
  rw [mul_one,dot_sub ha.open (hv n) hy hx,dot_comm _ (v n),dot_comm _ y] at hb'
  exact add_le_add ha' hb'

lemma sub_size_limit (ha : Tiny a)
    (hu : ∀ n, Cube (u n)) (hv : ∀ n, Cube (v n)) (hx : Cube x) (hy : Cube y)
    (h : Approaches u x) (g : Approaches v y) :
    Tendsto (fun n => size a (u n - v n)) atTop (𝓝 (size a (x-y))) := by
  have he (z w : Box forest) (hz : Cube z) (hw : Cube w) :
      size a (z-w) = Real.sqrt (dot a z z - dot a w z - (dot a z w - dot a w w)) := by
    rw [size,Moment.sq,dot_sub ha.open hz hw (hz.sub hw),dot_comm a z (z-w),dot_comm a w (z-w),
      dot_sub ha.open hz hw hz,dot_sub ha.open hz hw hw]
  simp only [he _ _ hx hy,he _ _ (hu _) (hv _)]
  exact ((dot_limit ha hu hu hx hx h h |>.sub (dot_limit ha hv hu hy hx g h)).sub
    ((dot_limit ha hu hv hx hy h g).sub (dot_limit ha hv hv hy hy g g))).sqrt


end
end OddSpin.Layer
