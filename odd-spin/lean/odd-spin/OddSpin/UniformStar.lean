module
public import OddSpin.StarSampling

@[expose] public section
open MeasureTheory Filter Topology
open OAI.DilutedSpinGlass OAI.DilutedSpinGlass.UniversalDictionary.Flexible
open scoped NNReal
namespace OddSpin.Link
noncomputable section
open OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement
open HeterogeneousMarks PhysicalRoot KernelTower PrescribedTree ConcreteReservoir
attribute [local instance] carrierMeasurable carrierBorel
open Layer OddSpin.Tree Kernel
open OAI.DilutedSpinGlass.UniversalDictionary


/-! # Both the star and the single-control variation, without remainders -/
open Counts ProbabilityTheory Moment
variable {L k : ℕ} {β c : ℝ} {d : ℝ≥0}

def calibrated (k : ℕ) (d : ℝ≥0) (c a : ℝ) :=
  c = (k+1:ℝ) * d * a^2

lemma calibrated.rates {a : ℝ} (h : calibrated k d c a) (ha : Tiny a) :
    Replacement.intensity k d = Layer.intensity c a := by
  have hp := ha.1
  unfold calibrated at h
  subst c
  apply NNReal.eq
  rw [rate_eq (by positivity),Replacement.intensity]
  push_cast; field_simp

lemma site (ha : Tiny (Real.tanh β)) (h : calibrated k d c (Real.tanh β)) (M : Menu L k) :
    siteVal d (signedTable k β) M =
      (path M).site c ha + (Replacement.intensity k d:ℝ) * Real.log (Real.cosh β) := by
  obtain ⟨B,hb,hf⟩ := finite_bound (signedTable k β)
  let r := Replacement.intensity k d
  let C := Real.log (Real.cosh β)
  have hi := ((star_regular L _ hb hf).map M.v).integrable r M.law
  have hg := (poisson_integrable_count r).mul_const C
  have he := integral_sub hi hg
  rw [integral_mul_const,poisson_mean] at he
  simp only [sample_value ha,C,add_sub_cancel_right] at he
  rw [Record.site,Layer.value,←h.rates ha]
  rw [siteVal,randomLength]
  simp_rw [sample_value ha]
  exact sub_eq_iff_eq_add.mp he.symm

lemma sample_change (ha : Tiny (Real.tanh β)) (M N : Menu L k) (n : ℕ) :
    sampling M.law n (fun xs => Fusion.marg (fairStar (signedTable k β)) N.law N.v (xs.map M.v)) =
    -(Real.tanh β^2/2) * dot (Real.tanh β)
      (vec (posterior (copiesOf ha (route M) n))) (path N).box + Real.log (Real.cosh β) := by
  simp only [Fusion.marg,FiniteLaw.expect_sub,FiniteLaw.expect_const,samp_sub,
    sample_value ha,sample_extra ha,revenue_add,insert_log _ _ (levels_of_ordered (grid_ordered L)) ha]
  change _ = _ * dot _ _ (vec (route N)) + _
  ring

lemma response (ha : Tiny (Real.tanh β)) (h : calibrated k d c (Real.tanh β)) (M N : Menu L k) :
    N.law.expect (fun a => Fusion.first d (signedTable k β) M (N.v a)) =
      -(Real.tanh β^2/2) * dot (Real.tanh β) ((path M).out c ha) (path N).box +
      Real.log (Real.cosh β) := by
  obtain ⟨_,_,hf⟩ := finite_bound (signedTable k β)
  unfold Fusion.first
  rw [←Fusion.site_marg _ _ _ _ _ (fair_step _ hf),Fusion.site,randomLength,h.rates ha]
  let r := Layer.intensity c (Real.tanh β)
  have hi : Integrable (fun n => dot (Real.tanh β) (vec (posterior (copiesOf ha (route M) n)))
      (path N).box) (poissonMeasure r) :=
    Integrable.of_bound .of_discrete _ (Eventually.of_forall fun n => by
      rw [Real.norm_eq_abs]
      exact dot_bound (vec_cube _) (path N).cube ha)
  simp_rw [sample_change ha]
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul,Record.out,reply,
    expected_dot _ (fun n => vec_cube _) (path N).cube ha.open]
  rfl



lemma balance (ha : Tiny (Real.tanh β)) (h : calibrated k d c (Real.tanh β)) (W : Stationary.Trial L)
    {ε : ℝ} (hb : Stationary.Balanced d (signedTable k β) W ε) (N : Menu L k) :
    |(-(Real.tanh β^2/2)) * (dot (Real.tanh β) ((path (W.partners k)).out c ha) (path N).box -
      dot (Real.tanh β) (row W).box (path N).box)| ≤ ε := by
  have he := FiniteLaw.abs_expect_le N.law (fun i => hb (N.v i))
  rw [FiniteLaw.expect_sub,response ha h] at he
  change |_ - fieldVal _ _ N| ≤ ε at he
  rw [cost _ ha] at he
  simpa only [mul_sub,add_sub_add_right_eq_sub] using he

theorem dictionary (hc : 0 ≤ c) (ha : Tiny (Real.tanh β)) (h : calibrated k d c (Real.tanh β))
    (W : Stationary.Trial L) (M : Menu L k) :
    Replacement.game d (signedTable k β) W.outer M - d * Real.log (Real.cosh β) =
      Moment.game k c (Real.tanh β) (S c (Real.tanh β)) (row W).box (path M).box := by
  rw [Replacement.game,site ha h,cost β ha,←Stationary.edge_identity,cost β ha,
    Moment.game,record_site hc ha, dot_comm _ (row W).box (path (W.partners k)).box,
    (partners_pow W k).dot_eq,dot_comm _ ((row W).box^k)]
  conv_rhs =>
    arg 1; arg 2; arg 1; rw [show c = _ from h]
  conv_rhs =>
    arg 2; arg 1; rw [show c = _ from h]
  rw [Replacement.intensity]
  push_cast
  field_simp
  ring

lemma diagonal (hc : 0 ≤ c) (ha : Tiny (Real.tanh β)) (h : calibrated k d c (Real.tanh β))
    (W : Stationary.Trial L) :
    Stationary.mp d (signedTable k β) W - d * Real.log (Real.cosh β) =
      Moment.game k c (Real.tanh β) (S c (Real.tanh β)) (row W).box (path (W.partners k)).box := by
  rw [← dictionary hc ha h, Stationary.mp,Replacement.game,Stationary.edge_identity,Replacement.intensity]
  push_cast
  ring

end
end OddSpin.Link
