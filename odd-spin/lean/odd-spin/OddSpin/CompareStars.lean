module
public import OddSpin.PoissonStar

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Comparison along a path of two types of marks -/
open ProbabilityTheory Moment Set
open Join (Rates Counts pressure cutRate jump left right)
open scoped NNReal
variable {ms : List ℝ} {a b c δ C : ℝ} {r : Rates} {k : ℕ}
  {v : Shape → ℝ} {F : Box forest → ℝ}

lemma compare_values (ho : ordered ms) (hc : 0≤c) (ha : Tiny a) (hb : Tiny b) (y z : Mark ms) :
    |value c hb z - value c ha y| ≤ c * (3*(b^2+a^2) + distAt (vec z) (vec y) 0)/2 := by
  obtain ⟨_,_,e⟩ := value_diff ho hc ha hb y z
  rw [e, mul_div_assoc]
  exact Replica.avg_bdd fun _ => by
    rw [abs_mul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left
      (log_replace _ _ _ (levels_of_ordered ho) hb ha) hc

def diffMark (F : Box forest → ℝ) (x : Roots ms) (ha : Tiny a) (y : Mark ms) :=
  (F (vec (posterior (extend x (packet ha y))))-F (vec (posterior x)))/a^2

lemma compare_response (hc : 0≤c) (ha : Tiny a) (hb : Tiny b) (y z : Mark ms)
    (hF : ∀ x, Cube x → |F x| ≤ C)
    (hE : ∀ (d : ℝ≥0) (X : ℕ → Box forest), (∀ n, Cube (X n)) →
      F (expected (poissonMeasure d) X) = ∫ n, F (X n) ∂poissonMeasure d) :
    ∃ t ∈ Ioo (0:ℝ) 1, F (reply c hb z) - F (reply c ha y) =
      ∫ n, c*(diffMark F (bags ha hb y z n) hb z - diffMark F (bags ha hb y z n) ha y)
        ∂Join.law (cutRate (intensity c a) (intensity c b) t) := by
  obtain ⟨t,ht,h⟩ := (Join.bounded_lips (F:=fun n => F (vec (posterior (bags ha hb y z n))))
    (fun n => hF _ (vec_cube _))).mvt (intensity c a) (intensity c b)
  rw [exp_left,exp_right] at h
  simp only [bags_left,bags_right] at h
  simp only [reply,hE _ _ (fun _ => vec_cube _)]
  refine ⟨t,ht,h.trans (integral_congr_ae (Eventually.of_forall fun n => ?_))⟩
  simp only [jump,bags_next,bags_next',rate_eq hc,diffMark]
  ring

def probe (i : ℕ) (v : Shape → ℝ) (x : Box forest) :=
  pairU (degree i) v (Tree.raw x (degree i))

lemma probe_bound (i : ℕ) (h : ∀ T, |v T| ≤ 1) (x : Box forest) (hx : Cube x) :
    |probe i v x| ≤ 1 := by
  refine Replica.avg_bdd (fun T => ?_)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (h T) (abs_nonneg _)).trans (by rw [one_mul]; exact hx.bd _ _)

lemma probe_change (i : ℕ) (hv : Test v) (x : Roots ms) (ha : Tiny a) (y : Mark ms) :
    diffMark (probe i v) x ha y =
      pairU (degree i) v (localChange (posterior x) y a (degree i)) := by
  rw [diffMark,probe,probe,pairU,pairU,pairU,
    ← integral_sub ((hv.mul (raw_test (vec_cube _) _)).int _)
      ((hv.mul (raw_test (vec_cube _) _)).int _), ←integral_div]
  refine integral_congr_ae ?_
  filter_upwards [valid_ae (degree i)] with T h
  rw [vec,vec,coord_raw _ _ _ h,coord_raw _ _ _ h,posterior_add ha x y (by unfold degree; omega) h]
  unfold localChange
  ring

lemma compare_old (ho : ordered ms) (hc : 0≤c) (ha : Tiny a) (hb : Tiny b) (y z : Mark ms)
    (i : ℕ) (hv : Test v) (hw : ∀ T, |v T| ≤ 1) (hδ : 0≤δ) :
    |probe i v (reply c hb z) - probe i v (reply c ha y)| ≤
      c * (2^degree i*8192*(b^2+a^2)*radius (degree i) v +
      2^degree i*64*(δ*radius (degree i) v + overflow δ (Moment.pair (vec z)) (Moment.pair (vec y)))) := by
  obtain ⟨_,_,h⟩ := compare_response hc ha hb y z (probe_bound i hw)
    (fun _ _ hh => expected_pairU _ hv hh)
  rw [h]
  refine Replica.avg_bdd fun n => ?_
  rw [abs_mul,abs_of_nonneg hc,probe_change i hv,probe_change i hv]
  exact mul_le_mul_of_nonneg_left
    (local_replace _ _ _ (levels_of_ordered ho) hb ha (by unfold degree; omega) hv hw hδ) hc


end
end OddSpin.Layer
