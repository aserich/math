module
public import OddSpin.BalancedFields

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Products of directing measures and conditional samples -/
open Set Moment OneStep
variable {k n : ℕ} {m a c : ℝ} {x : Box forest}

lemma preserve_vec {ι A B : Type} [Fintype ι] [MeasurableSpace A] [MeasurableSpace B]
    {f : ι → A → B} {μ : ι → Measure A} {ν : ι → Measure B} [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ i, MeasurePreserving (f i) (μ i) (ν i)) :
    MeasurePreserving (fun w i => f i (w i)) (Measure.pi μ) (Measure.pi ν) := by
  refine ⟨measurable_pi_iff.mpr fun i => (h i).measurable.comp (measurable_pi_apply i),?_⟩
  rw [Measure.pi_map_pi (fun i => (h i).measurable.aemeasurable)]
  simp_rw [fun i => (h i).map_eq]

def times (w : Fin k → Val) : Val := ⟨∏ i, (w i).val,
  abs_le.mp (prod_bounded (fun i => abs_le.mpr (w i).prop))⟩
@[fun_prop] lemma times_cont : Continuous (@times k) := by unfold times;fun_prop

def childTimes (w : Fin k → Child) : Child := (ProbabilityMeasure.pi w).map times
@[fun_prop] lemma childTimes_cont : Continuous (@childTimes k) :=
  (ProbabilityMeasure.continuous_map times_cont).comp ProbabilityMeasure.continuous_pi

def iid {A : Type} [MeasurableSpace A] (z : ProbabilityMeasure A) (n : ℕ) :=
  ProbabilityMeasure.pi (fun _ : Fin n => z)

def bundleLaw (z : Directing) (k : ℕ) : Directing := (iid z k).map childTimes

structure Realizes {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    (X : Base Ω S) (z : Directing) where
  root : Ω → Child
  leaf : Ω → S → Val
  law_root : MeasurePreserving root X.outer z.toMeasure
  law_leaf : ∀ i, MeasurePreserving (leaf i) X.inner (root i).toMeasure
  spin : ∀ w y, X.spin w y = (leaf w y).val

def group_law (z : Directing) (k : ℕ) :
    Realizes (OneStep.group (Tree.generate z) k) (bundleLaw z k) where
  root := childTimes
  leaf w y := times (fun i => Tree.draw (w i) (y i))
  law_root := ⟨childTimes_cont.measurable,rfl⟩
  law_leaf w := by
    have hh (i : Fin k) : MeasurePreserving (Tree.draw (w i)) volume (w i).toMeasure :=
      ⟨draw_meas.comp (measurable_const.prodMk measurable_id),draw_law _⟩
    exact (show MeasurePreserving times (ProbabilityMeasure.pi w).toMeasure (childTimes w).toMeasure
      from ⟨times_cont.measurable,rfl⟩).comp (preserve_vec hh)
  spin _ _ := rfl

lemma scalar_childTimes (w : Fin k → Child) (j : ℕ) :
    scalar j (childTimes w) = ∏ i, scalar j (w i) := by
  unfold scalar childTimes
  rw [ProbabilityMeasure.toMeasure_map,integral_map times_cont.measurable.aemeasurable (by fun_prop)]
  simp only [times,← Finset.prod_pow]
  exact integral_fintype_prod_eq_prod (fun (_ : Fin k) (r : Val) => (r.val:ℝ)^j)

lemma mixed_power (b : Labels n) (z : Directing) (k : ℕ) :
    Tree.mixed b (bundleLaw z k) = Tree.mixed b z ^ k := by
  unfold Tree.mixed bundleLaw
  rw [ProbabilityMeasure.toMeasure_map,integral_map childTimes_cont.measurable.aemeasurable
    (monomial_cont b).aestronglyMeasurable]
  have he (w : Fin k → Child) : monomial b (childTimes w) = ∏ i, monomial b (w i) := by
    simp only [monomial,scalar_childTimes]
    rw [Finset.prod_comm]
  simp_rw [he]
  simp only [iid,ProbabilityMeasure.toMeasure_pi]
  rw [integral_fintype_prod_eq_prod (fun _ => monomial b)]
  simp

lemma sym_power (m : ℝ) (z : Directing) (hk : 0<k) :
    symmetric m (bundleLaw z k) = (symmetric m z)^k := by
  funext i
  cases i with
  | zero =>
    funext t
    change Replica.plateau _ _ t = (Replica.plateau _ _ t)^k
    simp only [Replica.plateau,←pair_mixed,mixed_power]
    split <;> simp [zero_pow hk.ne']
  | succ i =>
    funext T
    simp only [symmetric,Pi.pow_apply,mixed_power]
    split <;> simp [zero_pow hk.ne']

theorem project_response (hc : 0≤c) (ha : Tiny a) (hm : m ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ domain) (hk : 0<k) :
    OneLevel (forestCut m) m (R c a ((proj (forestCut m) m x)^k)) := by
  obtain ⟨z,hz⟩ := project_mark hx hm
  apply level_response hc ha hm (domain_pow (projected_mem hm hx) k hk) (z:=bundleLaw z k)
  rw [sym_power _ _ hk]
  intro i
  filter_upwards [hz i] with t ht
  simp only [Pi.pow_apply,ht]


end
end OddSpin.Layer
