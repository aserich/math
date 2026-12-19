module
public import OddSpin.ProjectionTests

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The uniform two- and four-path inputs to the stability test -/
open Set Moment OneStep Replica
variable {x : Box forest} {m q : Heat.Coeff} {a c δ : ℝ}

lemma split_ne (r : ℝ) {i j n : ℕ} (hi : i<n) (hj : j<n) (he : i ≠ j) :
    ∀ᵐ T ∂law n, T i j ≠ r :=
  lift_ae (P:=fun t => t ≠ r) (marginal hi hj he) (by unfold Replica.unit; exact Measure.ae_ne _ _)

def testError (c : ℝ) := 131072*c

lemma thermal_pair (hc : 0<c) (ha : Tiny a) (hx : x ∈ domain)
    (hm : m.val ∈ Ioo (0:ℝ) 1) (hd : 0 ≤ δ) (h : Near x m q.val δ) :
    Near (R c a x) m (gaussianMoment m (c*q.val) 1) (testError c*(a^2+δ)) := by
  have hr := (mark hc.le ha hx).1
  have he : Measurable (Replica.plateau m.val (gaussianMoment m (c*q.val) 1)) := by
    unfold Replica.plateau
    exact measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const
  refine (proj_ae two_paths (P:=fun t => |Moment.pair (R c a x) t -
    Replica.plateau m (gaussianMoment m (c*q.val) 1) t| ≤ testError c*(a^2+δ))
    (measurableSet_le (continuous_abs.measurable.comp (hr.pair_meas.sub he)) measurable_const)).mpr ?_
  filter_upwards [valid_ae 2,split_ne m (n:=2) (i:=0) (j:=1) (by decide)
    (by decide) (by decide),near_thermal hc ha hx hm q hd h 0] with T ht hn hh
  rw [←normal_pair ht hm.2.le hn]
  refine hh.trans ?_
  norm_num [testError,allowance,degree]
  nlinarith [mul_nonneg hc.le (sq_nonneg a),mul_nonneg hc.le hd]

lemma thermal_four (hc : 0<c) (ha : Tiny a) (hx : x ∈ domain)
    (hm : m.val ∈ Ioo (0:ℝ) 1) (hd : 0 ≤ δ) (h : Near x m q.val δ) :
    ∀ᵐ T ∂law 4, m.val < T 0 1 →
      |Tree.raw (R c a x) 4 (switch T) -
      ref4 m (gaussianMoment m (c*q.val) 1) (gaussianMoment m (c*q.val) 2) (fourthView T)| ≤
        testError c*(a^2+δ) := by
  have hq := switch_law.quasiMeasurePreserving.ae (near_thermal hc ha hx hm q hd h 1)
  filter_upwards [valid_ae 4,split_ne m (n:=4) (i:=0) (j:=2) (by decide) (by decide) (by decide),
    split_ne m (n:=4) (i:=2) (j:=3) (by decide) (by decide) (by decide),hq] with T ht hn he hh ht'
  rw [←fourth_moment ht hm.2.le ht' hn he,←switch_product]
  refine hh.trans ?_
  norm_num [testError,allowance,degree]
  nlinarith [mul_nonneg hc.le hd]

theorem thermal_tests (hc : 0<c) (ha : Tiny a) (hx : x ∈ domain)
    (hm : m.val ∈ Ioo (0:ℝ) 1) (hv : 0 < c*q.val) (hd : 0 ≤ δ) (h : Near x m q.val δ) :
    Tests m (gaussianMoment m (c*q.val) 1) (gaussianMoment m (c*q.val) 2)
      (testError c*(a^2+δ)) (thirdTest (R c a x)) (fourthTest (R c a x)) := by
  have hr := (mark hc.le ha hx).1
  exact ⟨hr.pair_meas.comp measurable_snd.fst,(fourth_observed _).1,
    Eventually.of_forall fun t => hr.pair_bd _,
    (fourth_observed _).bound read_four ((raw_meas hr _).comp switch_law.measurable)
      (fun T => raw_bd hr _ _),
    s_pres.quasiMeasurePreserving.ae (thermal_pair hc ha hx hm hd h), fourth_local hr (gaussianMoment_abs hm.2.le hv _)
      (gaussianMoment_abs hm.2.le hv _) (thermal_four hc ha hx hm hd h)⟩


end
end OddSpin.Layer
