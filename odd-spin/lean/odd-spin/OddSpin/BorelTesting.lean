module
public import OddSpin.IteratedLaws
public import OddSpin.EmpiricalCut

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Passing prescribed-tree moments between atomic and Borel laws -/
open Set OneStep Moment
variable {ms ds : List ℝ} {n i : ℕ} {u : ℝ} {T : Shape}

lemma Ladder.ordered (hu : 0 ≤ u) (h : Ladder u (ms++[1])) : Kernel.ordered ms := by
  induction ms generalizing u with
  | nil => trivial
  | cons m ms ih =>
    have hp := hu.trans_lt h.1
    refine ⟨hp,?_,ih hp.le h.2⟩
    cases ms with
    | nil => exact h.2.1.le
    | cons => exact h.2.1.le

def borelMoment (x : Nested ms) (n : ℕ) (T : Shape) :=
  nestedTest T (Finset.range n) x

lemma atomic_seq (x : Nested ms) :
    ∃ z : ℕ → Spin ms, Tendsto (fun n => injectMark (z n)) atTop (𝓝 x) := by
  obtain ⟨v,hv,h⟩ := mem_closure_iff_seq_limit.mp (inject_dense ms x)
  choose z hz using hv
  exact ⟨z, (show (fun n => injectMark (z n)) = v from funext hz).symm ▸ h⟩

lemma atomic_test {x : Nested ms} {z : ℕ → Spin ms}
    (hz : Tendsto (fun n => injectMark (z n)) atTop (𝓝 x)) (n : ℕ) (T : Shape) :
    Tendsto (fun j => moment (z j) sign n T) atTop (𝓝 (borelMoment x n T)) := by
  have hh := ((nested_continuous ms T (Finset.range n)).tendsto x).comp hz
  simp only [Function.comp_def,test_injection] at hh
  exact hh

lemma borel_bound (x : Nested ms) (n : ℕ) (T : Shape) : |borelMoment x n T| ≤ 1 := by
  obtain ⟨z,hz⟩ := atomic_seq x
  exact le_of_tendsto (atomic_test hz n T).abs (Eventually.of_forall fun j =>
    moment_bd (z j) (fun b => (abs_sign b).le) n T)

lemma borel_reads (x : Nested ms) (n : ℕ) : Reads n ms (borelMoment x n) := by
  intro T U he
  obtain ⟨z,hz⟩ := atomic_seq x
  exact tendsto_nhds_unique_of_eventuallyEq (atomic_test hz n T) (atomic_test hz n U)
    (Eventually.of_forall fun j => moment_reads (z j) sign n T U he)

lemma borel_condition {x : Nested (mesh ms)} {z : ℕ → Mark ms}
    (hz : Tendsto (fun j => injectMark (z j)) atTop (𝓝 x))
    (i : ℕ) (ds : List ℝ) (T : Shape) :
    Tendsto (fun j => retainedAvg (degree i) ds (Tree.raw (vec (z j)) (degree i)) T)
      atTop (𝓝 (retainedAvg (degree i) ds (borelMoment x (degree i)) T)) := by
  unfold retainedAvg
  refine Tendsto.div_const ?_ _
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun j => (raw_meas (vec_cube (z j)) _).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun j => Eventually.of_forall fun U =>
      (Real.norm_eq_abs _).trans_le (raw_bd (vec_cube (z j)) _ U)
  filter_upwards [portion_ae (degree i) ds T] with U hu
  simp_rw [show ∀ j, Tree.raw (vec (z j)) (degree i) U = moment (z j) sign (degree i) U from
    fun j => coord_raw _ _ _ hu.1.1]
  exact atomic_test hz (degree i) U


end
end OddSpin.Layer
