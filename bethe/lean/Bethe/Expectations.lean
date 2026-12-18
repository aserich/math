module
public import Bethe.PaperConfiguration
public import Bethe.GWNormalizer
public import Bethe.VaryingProbability

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

/-! The expectations in Theorem 8. In particular J is finite at
all message laws, even when the size-biased degree has infinite mean. -/

variable {W c : ℝ}

namespace GW.Data
variable (D : Data W) (ξ : Law)

theorem messages_ae : ∀ᵐ z ∂D.inputs ξ, ∀ j, 0 ≤ (z j).2 := by
  refine ae_all_iff.mpr fun j => ?_
  exact (single (D.weights.prod ξ.μ) j).quasiMeasurePreserving.ae
    (measurePreserving_snd.quasiMeasurePreserving.ae ξ.nonneg)

/-- The update sends every message law to a probability law on [0,∞).
There is no moment bound on the inputs. -/
theorem update_law [D.Positive] (hc : 0 < c) :
    IsProbabilityMeasure (D.R c ξ) ∧ ∀ᵐ u ∂D.R c ξ, 0 ≤ u := by
  refine ⟨map_prob _ (update_m c),?_⟩
  apply (ae_map_iff (update_m c).aemeasurable (measurableSet_le measurable_const measurable_id)).mpr
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae (D.messages_ae ξ)] with z hz
  exact add_nonneg z.1.2.property.1 (sum_nonneg fun j _ =>
    g_nn hc (z.2 j).1.property.1 (hz j))

/-- The vertex term grows at most linearly in the original root
degree. The edge term and normalization correction are bounded. -/
theorem normalizers (hc : 0 < c) :
    Integrable (fun z => siteLog c z.1 z.2) (D.receivers ξ) ∧
    Integrable (fun z => pairLog c z.2.1 z.1 z.2.2) (D.pairLaw ξ) ∧
    Integrable (fun w => log (1+w.val)) D.weights := by
  refine ⟨?_,?_,?_⟩
  · have hi : Integrable (fun z => (z.1.1:ℝ)) (D.receivers ξ) :=
      measurePreserving_fst.integrable_comp_of_integrable D.finite
    refine ((integrable_const (log 2 + W + |log c|)).add
      (hi.mul_const W)).mono' (siteLog_m c).aestronglyMeasurable ?_
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae (D.messages_ae ξ)] with z hz
    rw [Real.norm_eq_abs]
    exact site_log_bound hc z.1 z.2 hz
  · refine (integrable_const W).mono' (pairLog_m c).aestronglyMeasurable ?_
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae ξ.nonneg,
      measurePreserving_snd.quasiMeasurePreserving.ae
        (measurePreserving_snd.quasiMeasurePreserving.ae ξ.nonneg)] with z h1 h2
    have h := pair_bound hc z.2.1.property.1 h1 h2
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2.trans z.2.1.property.2
  · refine int_bound (L:=W) (by fun_prop) fun w => ?_
    have hw := w.property.1
    rw [abs_of_nonneg (log_nonneg (le_add_of_nonneg_right hw))]
    exact (log_le_sub_one_of_pos (by positivity)).trans (by simpa using w.property.2)

end GW.Data

namespace CM
variable {D : GW.Data W} (K : Fields D) (hc : 0 < c)

theorem Config.matched_integrable (C : Config) :
    Integrable (C.original hc) (C.matchedLaw K) := by
  refine int_bound (L:=C.cap c W) (C.original_meas hc) fun x => ?_
  have h := C.bound hc (x.1.realize,x.2)
  exact (abs_of_nonneg h.1).trans_le h.2

/-- Both modes of convergence use the same uniform matching measure.
Explicit integrability is included in Sampled.InL1. -/
theorem matching_iff (C : ℕ → Config) (a : ℝ) :
    MatchingLimits C K hc a ↔
      Sampled.InL1 (fun n => (C n).matchedLaw K) (fun n => (C n).original hc) a ∧
      Sampled.InProb (fun n => (C n).matchedLaw K) (fun n => (C n).original hc) a :=
  ⟨fun h => ⟨⟨fun n => (C n).matched_integrable K hc,h.1⟩,h.2⟩, fun h => ⟨h.1.2,h.2⟩⟩

include hc in
theorem isolated_integrable :
    Integrable (fun b => log (exp b.val+c)) (K.kernel 0) := by
  refine int_bound (L:=log (exp W+c)) (by fun_prop) fun b => ?_
  have hb : 1 ≤ exp b.val + c :=
    (one_le_exp_iff.mpr b.property.1).trans (le_add_of_nonneg_right hc.le)
  rw [abs_of_nonneg (log_nonneg hb)]
  exact log_le_log (zero_lt_one.trans_le hb) (add_le_add_left (exp_le_exp.mpr b.property.2) _)

end CM
end
end Bethe
