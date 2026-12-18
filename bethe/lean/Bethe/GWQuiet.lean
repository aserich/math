module
public import Bethe.GWActivityTree

@[expose] public section
namespace Bethe.GW
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

def quiet : Law where
  μ := Measure.dirac 0
  nonneg := (ae_dirac_iff (measurableSet_le measurable_const measurable_id)).mpr le_rfl

theorem quiet_ae : ∀ᵐ u ∂quiet.μ, u = 0 :=
  (ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)).mpr rfl

theorem Law.ext {ξ η : Law} (h : ξ.μ = η.μ) : ξ = η := by
  cases ξ
  cases η
  congr

namespace Data
variable {W c w : ℝ} (D : Data W) (hw : 0 ≤ w)

variable [D.Positive]

omit [D.Positive] in
theorem quiet_tip : ∀ᵐ t ∂(D.activity hw).palm, t.2.val = 0 := by
  rw [← (D.tip_law hw).map_eq]
  exact (ae_map_iff (clearTip_m hw).aemeasurable
    (measurableSet_eq_fun measurable_snd.subtype_val measurable_const)).mpr
      (Eventually.of_forall fun _ => rfl)

omit [D.Positive] in
theorem quiet_inputs : ∀ᵐ z ∂(D.activity hw).inputs quiet, ∀ i, (z i).2 = 0 ∧ (z i).1.val = w := by
  refine ae_all_iff.mpr fun i => ?_
  have hi := single ((D.activity hw).weights.prod quiet.μ) i
  exact hi.quasiMeasurePreserving.ae ((measurePreserving_snd.quasiMeasurePreserving.ae quiet_ae).and
    (measurePreserving_fst.quasiMeasurePreserving.ae (D.one_weight hw)))

theorem quiet_fixed : (D.activity hw).R c quiet = quiet.μ := by
  let E := D.activity hw
  have he : ∀ᵐ z ∂E.senders quiet, update c z.1 z.2 = 0 := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (D.quiet_tip hw),
      measurePreserving_snd.quasiMeasurePreserving.ae (D.quiet_inputs hw)] with z hz hi
    have hh (i : ℕ) := (hi i).1
    change z.1.2.val = 0 at hz
    simp only [update,hz,hh,g_zero,sum_const_zero,add_zero]
  have hm := Measure.map_congr (mβ:=inferInstance) he
  rw [Measure.map_const,measure_univ,one_smul] at hm
  exact hm

omit [D.Positive] in
theorem quiet_edge (hc : 0 < c) :
    (∫ z, pairLog c z.2.1 z.1 z.2.2 ∂(D.activity hw).pairLaw quiet) = log (1+w/(1+c)) := by
  let E := D.activity hw
  have he : ∀ᵐ z ∂E.pairLaw quiet, pairLog c z.2.1 z.1 z.2.2 = log (1+w/(1+c)) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae quiet_ae,
      measurePreserving_snd.quasiMeasurePreserving.ae
        ((measurePreserving_fst.quasiMeasurePreserving.ae (D.one_weight hw)).and
          (measurePreserving_snd.quasiMeasurePreserving.ae quiet_ae))] with z h1 h2
    change z.1 = 0 at h1
    change z.2.1.val = w ∧ z.2.2 = 0 at h2
    rw [h1,h2.1,h2.2,pair_eq hc,spin_zero,Channel.M,Channel.same_floor hc,floorProb]
    congr 1;ring
  exact (integral_congr_ae he).trans (by simp)

omit [D.Positive] in
theorem quiet_site (hc : 0 < c) :
    (∫ z, siteLog c z.1 z.2 ∂(D.activity hw).receivers quiet) =
      log (1+c) + D.mean*log (1+w/(1+c)) := by
  let E := D.activity hw
  have he : ∀ᵐ z ∂E.receivers quiet, siteLog c z.1 z.2 =
      log (1+c) + (z.1.1:ℝ)*log (1+w/(1+c)) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (D.zero_site hw),
      measurePreserving_snd.quasiMeasurePreserving.ae (D.quiet_inputs hw)] with z hz hi
    have hh (i : ℕ) : (z.2 i).2 = 0 := (hi i).1
    have hh' (i : ℕ) : (z.2 i).1.val = w := (hi i).2
    change z.1.2.val = 0 at hz
    have hm : Channel.minus c w (floorProb c) = 1+w/(1+c) := by
      unfold Channel.minus floorProb;field_simp;ring
    simp only [siteLog_split hc,hz,hh,hh',g_zero,sum_const_zero,add_zero,exp_zero,
      spin_zero,hm,sum_const,card_range,nsmul_eq_mul]
  have ht := measurePreserving_fst (μ:=E.sites) (ν:=E.inputs quiet)
  have hn : Measurable (fun s : Site w => (s.1:ℝ)) :=
    meas_discrete (fun n : ℕ => (n:ℝ)) measurable_fst
  refine (integral_congr_ae he).trans ?_
  erw [integral_add (integrable_const _) ((ht.integrable_comp_of_integrable E.finite).mul_const _),
    integral_mul_const,expectation ht hn,integral_const,probReal_univ,one_smul]
  rw [← D.mean_activity hw]
  rfl

omit [D.Positive] in
theorem correction_activity : (D.activity hw).correction = D.mean/2*log (1+w) := by
  rw [correction,D.mean_activity]
  change _ * (∫ e : Mark w, log (1+e.val) ∂Measure.dirac (⟨w,hw,le_rfl⟩ : Mark w)) = _
  rw [integral_dirac]

theorem quiet_value (hc : 0 < c) :
    (D.activity hw).J c quiet = (D.activity hw).limitTree.B₀ c + (D.activity hw).correction := by
  rw [J,D.quiet_site hw hc,D.quiet_edge hw hc,D.correction_activity,
    (D.activity hw).base (D.one_weight hw),D.mean_activity,Tree.baseBond,
    log_div (by have := hw;positivity) (by have := hw;positivity)]
  ring

end Data
end
end Bethe.GW
