module
public import OddSpin.ExpectedBox

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The finite-mesh Poisson star and its response -/
open ProbabilityTheory Moment Join Set
open scoped NNReal
variable {ms : List ℝ} {a b c : ℝ} {r : Rates}

lemma zero_poisson : poissonMeasure 0 = Measure.dirac 0 := by
  apply Measure.ext_of_singleton
  intro n
  rw [poissonMeasure_singleton]
  cases n <;> simp

lemma exp_left (d : ℝ≥0) (F : Counts → ℝ) :
    pressure F (d,0) = ∫ n, F (n,0) ∂poissonMeasure d := by
  simp only [pressure,Join.law,zero_poisson,Measure.prod_dirac,integral_map
    (AEMeasurable.of_discrete) (AEStronglyMeasurable.of_discrete)]

lemma exp_right (d : ℝ≥0) (F : Counts → ℝ) :
    pressure F (0,d) = ∫ n, F (0,n) ∂poissonMeasure d := by
  simp only [pressure,Join.law,zero_poisson,Measure.dirac_prod,integral_map
    (AEMeasurable.of_discrete) (AEStronglyMeasurable.of_discrete)]

def intensity (c a : ℝ) := (c/a^2).toNNReal

lemma rate_eq (hc : 0≤c) (a : ℝ) : (intensity c a : ℝ) = c/a^2 :=
  Real.coe_toNNReal _ (by positivity)

def copiesOf (ha : Tiny a) (y : Mark ms) (n : ℕ) : Roots ms := copies (0::ms) (packet ha y) n

lemma bags_left (ha : Tiny a) (hb : Tiny b) (y z : Mark ms) (n : ℕ) :
    bags ha hb y z (n,0) = copiesOf ha y n := by
  unfold bags lists bundle
  simp only [copies]
  rw [fuse_comm,unit_copies]; rfl

lemma bags_right (ha : Tiny a) (hb : Tiny b) (y z : Mark ms) (n : ℕ) :
    bags ha hb y z (0,n) = copiesOf hb z n :=
  unit_copies _ _ _

lemma bags_next (ha : Tiny a) (hb : Tiny b) (y z : Mark ms) (n : Counts) :
    bags ha hb y z (n+left) = extend (bags ha hb y z n) (packet ha y) :=
  bundle_succ_left .. 

lemma bags_next' (ha : Tiny a) (hb : Tiny b) (y z : Mark ms) (n : Counts) :
    bags ha hb y z (n+right) = extend (bags ha hb y z n) (packet hb z) :=
  bundle_succ_right ..

def value (c : ℝ) (ha : Tiny a) (y : Mark ms) :=
  ∫ n, revenue (copiesOf ha y n) ∂poissonMeasure (intensity c a)

def reply (c : ℝ) (ha : Tiny a) (y : Mark ms) :=
  expected (poissonMeasure (intensity c a)) (fun n => vec (posterior (copiesOf ha y n)))

def middle (r : Rates) (ha : Tiny a) (hb : Tiny b) (y z : Mark ms) :=
  expected (Join.law r) (fun n => vec (posterior (bags ha hb y z n)))

lemma middle_cube (r : Rates) (ha : Tiny a) (hb : Tiny b) (y z : Mark ms) :
    Cube (middle r ha hb y z) := expected_bdd _ (fun _ => vec_cube _)

lemma reply_cube (c : ℝ) (ha : Tiny a) (y : Mark ms) :
    Cube (reply c ha y) := expected_bdd _ (fun _ => vec_cube _)

lemma middle_left (c : ℝ) (ha : Tiny a) (hb : Tiny b) (y z : Mark ms) :
    middle (intensity c a,0) ha hb y z = reply c ha y := by
  funext i t
  change pressure (fun n => vec (posterior (bags ha hb y z n)) i t) _ = _
  rw [exp_left]
  simp_rw [bags_left]; rfl

lemma middle_right (c : ℝ) (ha : Tiny a) (hb : Tiny b) (y z : Mark ms) :
    middle (0,intensity c b) ha hb y z = reply c hb z := by
  funext i t
  change pressure (fun n => vec (posterior (bags ha hb y z n)) i t) _ = _
  rw [exp_right]
  simp_rw [bags_right]; rfl

lemma value_diff (ho : ordered ms) (hc : 0≤c) (ha : Tiny a) (hb : Tiny b) (y z : Mark ms) :
    ∃ t ∈ Ioo (0:ℝ) 1, value c hb z - value c ha y =
      ∫ n, c * (logChange (posterior (bags ha hb y z n)) z b -
        logChange (posterior (bags ha hb y z n)) y a)
        ∂Join.law (cutRate (intensity c a) (intensity c b) t) := by
  obtain ⟨t,ht,h⟩ := (profits_lips ho ha hb y z).mvt (intensity c a) (intensity c b)
  rw [exp_left,exp_right] at h
  simp only [profits,bags_left,bags_right] at h
  refine ⟨t,ht,h.trans (integral_congr_ae (Eventually.of_forall fun n => ?_))⟩
  simp only [jump,profits,bags_next,bags_next',revenue_add,rate_eq hc,logChange]
  ring


end
end OddSpin.Layer
