module
public import OddSpin.ContinuousForm

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The intermediate response at a moving secant point -/
open Moment Set
variable {x y w : Box forest} {u v : ℕ → Box forest} {a b c t : ℝ}

lemma inter_distance (x y : Box forest) (s t : ℝ) (i : ℕ) :
    distAt (inter s x y) (inter t x y) i = |s-t| * distAt y x i := by
  rw [distAt,distAt,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with j
  rw [←abs_mul]
  unfold inter; congr 1; ring

lemma inter_limit (hx : Cube x) (hy : Cube y)
    (hu : ∀ n, Cube (u n)) (hv : ∀ n, Cube (v n)) (h : Approaches u x) (g : Approaches v y)
    {s : ℕ → ℝ} (hs : ∀ n, s n ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hl : Tendsto s atTop (𝓝 t)) :
    Approaches (fun n => inter (s n) (u n) (v n)) (inter t x y) := by
  intro i
  have hf := ((h i).add (g i)).add (((hl.sub_const t).abs).mul_const (distAt y x i))
  simp only [sub_self,abs_zero,zero_mul,zero_add] at hf
  refine squeeze_zero (fun _ => dist_ge ..) (fun n => ?_) hf
  apply (triangleAt (cube_inter (hs n) (hu n) (hv n)) (cube_inter (hs n) hx hy)
    (cube_inter ht hx hy) i).trans
  rw [inter_distance]
  exact add_le_add_left (near_inter (hs n) (hu n) (hv n) hx hy i) _

lemma intermediate {M : ℕ → List ℝ} (hc : 0 ≤ c) (ha : Tiny a)
    (hx : x ∈ domain) (hy : y ∈ domain) (hM : ∀ n, ordered (M n))
    {X Y : ∀ n, Mark (M n)} (h : Approaches (fun n => vec (X n)) x)
    (g : Approaches (fun n => vec (Y n)) y) {s : ℕ → ℝ} (hs : ∀ n, s n ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hl : Tendsto s atTop (𝓝 t)) :
    Approaches (fun n => middle (Join.rates (intensity c a) (s n)) ha ha (X n) (Y n))
      (R c a (inter t x y)) := by
  have h₁ := inter_limit hx.1 hy.1 (fun n => vec_cube (X n)) (fun n => vec_cube (Y n)) h g
    (fun n => Ioo_subset_Icc_self (hs n)) ht hl
  have h₂ : Approaches (fun n => vec (mixture (hs n) (X n) (Y n))) (inter t x y) := by
    intro i
    simp only [dist_congr (mixture_same (hs _) _ _)]
    exact h₁ i
  intro i
  simp only [dist_congr (mixture_posterior c ha (hs _) _ _)]
  exact ((solution_graph hc ha (domain_mix hx hy ht)).on_mesh hc hM h₂).2 i

lemma weak_limit (ha : Tiny a) (hx : Cube x) (hu : ∀ n, Cube (u n)) (h : Approaches u x)
    (hw : Bdd w b) :
    Tendsto (fun n => dot a (u n) w) atTop (𝓝 (dot a x w)) := by
  have hh := (approach_gap hu hx h).mul_const b
  rw [zero_mul] at hh
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hh)
  rw [Real.dist_eq,←dot_sub ha.open (hu n) hx hw]
  exact dot_near ha (hu n) hx hw

lemma weak_diff (ha : Tiny a) (hx : Cube x) (hy : Cube y)
    (hu : ∀ n, Cube (u n)) (hv : ∀ n, Cube (v n)) (h : Approaches u x) (g : Approaches v y)
    (hw : Bdd w b) :
    Tendsto (fun n => dot a (u n-v n) w) atTop (𝓝 (dot a (x-y) w)) := by
  simp only [dot_sub ha.open (hu _) (hv _) hw,dot_sub ha.open hx hy hw]
  exact (weak_limit ha hx hu h hw).sub (weak_limit ha hy hv g hw)


end
end OddSpin.Layer
