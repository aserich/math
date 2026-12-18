module
public import Bethe.GWCrossing
public import Bethe.ResponseMaximum

@[expose] public section
namespace Bethe.GW
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

def messageMean (ξ : Law) := ∫⁻ u, ENNReal.ofReal u ∂ξ.μ

theorem quiet_of_zero {ξ : Law} (he : messageMean ξ = 0) : ξ = quiet := by
  have ha := (lintegral_eq_zero_iff (measurable_id (α:=ℝ)).ennreal_ofReal).mp he
  have hl : (fun x : ℝ => x) =ᵐ[ξ.μ] fun _ => 0 := by
    filter_upwards [ha,ξ.nonneg] with u hu hn
    exact (ENNReal.ofReal_eq_zero.mp hu).antisymm hn
  have hh := Measure.map_congr (mβ:=inferInstance) hl
  change ξ.μ.map id = _ at hh
  rw [Measure.map_id,Measure.map_const,measure_univ,one_smul] at hh
  exact Law.ext hh

namespace Data
variable {W c w : ℝ} (D : Data W) [D.Positive] (hw : 0 ≤ w) {ξ : Law}

def offspring := D.factorial / ENNReal.ofReal D.mean

theorem counts :
    (∫⁻ t, (Branch.count t : ℝ≥0∞) ∂(D.activity hw).palm) = D.offspring := by
  have hm := meas_discrete (fun i : ℕ => (i:ℝ≥0∞)) (Branch.count_m (W:=w))
  rw [← (D.tip_law hw).lintegral_comp hm]
  exact D.descendants_mean

omit [D.Positive] in
theorem one_child (ξ : Law) (i : ℕ) :
    MeasurePreserving (fun z => (z i).2) ((D.activity hw).inputs ξ) ξ.μ :=
  measurePreserving_snd.comp (single ((D.activity hw).weights.prod ξ.μ) i)

omit [D.Positive] in
theorem uniform_input (ξ : Law) :
    ∀ᵐ z ∂(D.activity hw).inputs ξ, ∀ i, 0 ≤ (z i).2 ∧ (z i).1.val = w := by
  refine ae_all_iff.mpr fun i => ?_
  have hi := single ((D.activity hw).weights.prod ξ.μ) i
  exact hi.quasiMeasurePreserving.ae ((measurePreserving_snd.quasiMeasurePreserving.ae ξ.nonneg).and
    (measurePreserving_fst.quasiMeasurePreserving.ae (D.one_weight hw)))

theorem score_mean (ξ : Law) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, ∑ i ∈ range (Branch.count z.1), f (z.2 i).2 ∂(D.activity hw).senders ξ) =
      D.offspring * ∫⁻ u, f u ∂ξ.μ := by
  have hm : Measurable fun z : Tip w × Inputs w => ∑ i ∈ range (Branch.count z.1), f (z.2 i).2 :=
    meas_sum (meas_discrete range (Branch.count_m.comp measurable_fst))
      (fun i => hf.comp ((measurable_pi_apply i).comp measurable_snd).snd)
  rw [senders,lintegral_prod _ hm.aemeasurable,← D.counts hw,← lintegral_mul_const _
    (meas_discrete (fun i : ℕ => (i:ℝ≥0∞)) Branch.count_m)]
  refine lintegral_congr fun t => ?_
  change (∫⁻ y, ∑ i ∈ range (Branch.count t), f (y i).2 ∂(D.activity hw).inputs ξ) = _
  rw [lintegral_finsetSum (range (Branch.count t))
    (f:=fun i (z : Inputs w) => f (z i).2) (fun i _ => hf.comp (measurable_pi_apply i).snd)]
  refine (sum_congr rfl fun i _ => (D.one_child hw ξ i).lintegral_comp hf).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]

theorem fixed_mean (hc : 0 < c) (h : (D.activity hw).R c ξ = ξ.μ) :
    messageMean ξ = D.offspring * ∫⁻ u, ENNReal.ofReal (g c w u) ∂ξ.μ := by
  have hm : Measurable fun u => ENNReal.ofReal (g c w u) := by
    unfold g
    fun_prop
  have hu : MeasurePreserving (fun z => update c z.1 z.2)
      ((D.activity hw).senders ξ) ξ.μ := ⟨update_m c,h⟩
  rw [messageMean,← hu.lintegral_comp (f:=ENNReal.ofReal) (measurable_id (α:=ℝ)).ennreal_ofReal,
    ← D.score_mean hw ξ hm]
  apply lintegral_congr_ae
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (D.quiet_tip hw),
    measurePreserving_snd.quasiMeasurePreserving.ae (D.uniform_input hw ξ)] with z hz hi
  change z.1.2.val = 0 at hz
  have hh (i : ℕ) : (z.2 i).1.val = w := (hi i).2
  simp only [update,hz,zero_add,hh,Branch.count]
  exact ENNReal.ofReal_sum_of_nonneg fun i _ => g_nn hc hw (hi i).1

end Data
end
end Bethe.GW
