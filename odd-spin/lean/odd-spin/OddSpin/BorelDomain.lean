module
public import OddSpin.RefineProjection

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Borel mesh moments belong to the completed domain -/

open Set OneStep Moment
variable {ms ds : List ℝ} {n i : ℕ} {u : ℝ} {T : Shape}

def borelBox (x : Nested ms) : Box forest := pack (borelMoment x)

lemma borel_raw (x : Nested ms) (h : Valid (degree i) T) :
    Tree.raw (borelBox x) (degree i) T = borelMoment x (degree i) T := by
  rw [raw_at]
  cases i with
  | zero =>
    change borelMoment x 2 (duo (T 0 1)) = _
    rw [duo_at h]; rfl
  | succ => rfl

lemma borel_cube (x : Nested ms) : Cube (borelBox x) where
  meas i := by
    cases i with
    | zero => exact (borel_reads x 2).meas.comp duo_meas
    | succ i => exact (borel_reads x (degree (i+1))).meas
  bd i := by
    cases i with
    | zero => exact fun t => borel_bound x 2 (duo t)
    | succ i => exact borel_bound x (degree (i+1))

lemma borel_profile (ho : ordered ms) (x : Nested (mesh ms)) :
    Heat.CDF (pair (borelBox x)) := by
  obtain ⟨z,hz⟩ := atomic_seq x
  have hh (t : ℝ) :
      Tendsto (fun j => pair (vec (z j)) t) atTop (𝓝 (pair (borelBox x) t)) :=
    atomic_test hz 2 (duo t)
  exact ⟨⟨(borel_cube x).meas 0,fun t =>
    isClosed_Icc.mem_of_tendsto (hh t) (Eventually.of_forall fun j => (pair_cdf (z j) ho).range t)⟩,
    fun a b hab => le_of_tendsto_of_tendsto (hh a) (hh b)
      (Eventually.of_forall fun j => (pair_cdf (z j) ho).mono hab)⟩

lemma borel_app {x : Nested (mesh ms)} {z : ℕ → Mark ms}
    (hz : Tendsto (fun j => injectMark (z j)) atTop (𝓝 x)) :
    Approaches (fun j => vec (z j)) (borelBox x) := by
  intro i
  simp_rw [raw_dist (vec_cube _) (borel_cube x)]
  have he (j) := ((raw_test (vec_cube (z j)) (degree i)).sub'
    (raw_test (borel_cube x) (degree i))).abs
  have h := tendsto_integral_of_dominated_convergence (μ:=law (degree i))
    (F:=fun j T => |Tree.raw (vec (z j)) (degree i) T - Tree.raw (borelBox x) (degree i) T|)
    (f:=fun _ => 0) (fun _ => 1+1)
    (fun j => (he j).meas.aestronglyMeasurable) (integrable_const _)
    (fun j => Eventually.of_forall fun T => by
      rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans (add_le_add (raw_bd (vec_cube _) ..) (raw_bd (borel_cube _) ..)))
  simp only [integral_zero] at h
  refine h ?_
  filter_upwards [valid_ae _] with T ht
  simp only [borel_raw x ht,show ∀ j, Tree.raw (vec (z j)) (degree i) T =
    moment (z j) sign (degree i) T from fun j => coord_raw _ _ _ ht]
  simpa only [sub_self,abs_zero] using
    ((atomic_test hz (degree i) T).sub_const (borelMoment x (degree i) T)).abs

theorem borel_mem (ho : ordered ms) (x : Nested (mesh ms)) : borelBox x ∈ domain := by
  obtain ⟨z,hz⟩ := atomic_seq x
  exact ⟨borel_cube _,borel_profile ho _,fun j => ⟨ms,ho,z j⟩,borel_app hz⟩


end
end OddSpin.Layer
