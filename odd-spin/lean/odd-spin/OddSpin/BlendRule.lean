module
public import OddSpin.Thinning

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Segments of finite mark vectors and their star values -/
open Moment Set OneStep
variable {ms : List ℝ} {a b c t : ℝ} {x y : Box forest}

lemma view_ae {i : ℕ} {p : (axis forest i).Ω → Prop} (h : MeasurableSet {x | p x}) :
    (∀ᵐ w ∂(axis forest i).law, p w) ↔ ∀ᵐ T ∂law (degree i), p (view i T) := by
  rw [←(view_law i).map_eq]
  exact ae_map_iff (view_law i).measurable.aemeasurable h

lemma same_raw (h : Same x y) (i : ℕ) :
    Tree.raw x (degree i) =ᵐ[law (degree i)] Tree.raw y (degree i) := by
  have hv := h i
  rw [←(view_law i).map_eq] at hv
  rw [raw_at,raw_at]
  exact ae_of_ae_map (view_law i).measurable.aemeasurable (p:=fun t => x i t = y i t) hv

lemma raw_same (hx : Bdd x a) (hy : Bdd y b)
    (h : ∀ i, Tree.raw x (degree i) =ᵐ[law (degree i)] Tree.raw y (degree i)) :
    Same x y := by
  intro i
  apply (view_ae (i:=i) (p:=fun t => x i t = y i t)
    (measurableSet_eq_fun (hx.meas i) (hy.meas i))).mpr
  simpa only [raw_at] using! h i

def inter (t : ℝ) (x y : Box forest) : Box forest :=
  fun i w => (1-t)*x i w+t*y i w

lemma cube_inter (ht : t ∈ Icc (0:ℝ) 1) (hx : Cube x) (hy : Cube y) :
    Cube (inter t x y) where
  meas i := ((hx.meas i).const_mul _).add ((hy.meas i).const_mul _)
  bd i u := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    nlinarith [hx.bd i u,hy.bd i u,ht.1,ht.2]

lemma mixture_same (ht : t ∈ Ioo (0:ℝ) 1) (x y : Mark ms) :
    Same (vec (mixture ht x y)) (inter t (vec x) (vec y)) := by
  refine raw_same (vec_cube _) (cube_inter (Ioo_subset_Icc_self ht) (vec_cube _) (vec_cube _)) ?_
  intro i
  filter_upwards [valid_ae (degree i)] with T h
  have hp : 0 < degree i := by unfold degree; omega
  change _ = (1-t)*Tree.raw (vec x) (degree i) T + t*Tree.raw (vec y) (degree i) T
  simp only [vec,coord_raw _ _ i h,moment_zero _ hp h,mixture,kids_node,blend_avg]

lemma mixture_cost (ho : ordered ms) (c : ℝ) (ha : Tiny a) (ht : t ∈ Ioo (0:ℝ) 1)
    (y z : Mark ms) :
    Join.curve (intensity c a) (intensity c a) (profits ha ha y z) t =
      value c ha (mixture ht y z) :=
  thinner ha ht y z _ (price ms) ((profits_lips ho ha ha y z).int₀ _)

lemma mixture_posterior (c : ℝ) (ha : Tiny a) (ht : t ∈ Ioo (0:ℝ) 1)
    (y z : Mark ms) :
    Same (middle (Join.rates (intensity c a) t) ha ha y z)
      (reply c ha (mixture ht y z)) := by
  refine raw_same (middle_cube ..) (reply_cube ..) fun i => ?_
  filter_upwards [valid_ae (degree i)] with T h
  have hk : 0 < degree i := by unfold degree; omega
  simp only [middle,reply,expected_raw,vec,coord_raw _ _ i h,posterior_moment _ hk h]
  apply thinner
  exact Replica.bounded .of_discrete (fun _ => avg_le _ (fun _ => moment_bd _ signs _ _))


end
end OddSpin.Layer
