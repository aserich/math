module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace Bethe.Cube
noncomputable section
open Finset Real Filter Topology MeasureTheory intervalIntegral
open scoped Classical

open scoped ENNReal

/-- The area under the positive part of log(x/t) on t>0 is x.
Use the truncated function to include zero weights without a limit. -/
def stretch (x : ℝ) : ℝ → ℝ := (Set.Ioc 0 x).indicator (fun t => log x - log t)

theorem stretch_nn (x t : ℝ) : 0 ≤ stretch x t :=
  by
    unfold stretch
    apply Set.indicator_nonneg
    intro y h
    exact sub_nonneg.mpr (log_le_log h.1 h.2)

theorem stretch_le {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    log x - log t ≤ stretch x t := by
  rcases le_or_gt t x with h|h
  · unfold stretch
    rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht,h⟩)]
  exact (sub_nonpos.mpr (log_le_log hx h.le)).trans (stretch_nn _ _)

theorem stretch_int {x : ℝ} (hx : 0 ≤ x) : Integrable (stretch x) volume := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
    (intervalIntegrable_const.sub intervalIntegrable_log')

theorem area {x : ℝ} (hx : 0 ≤ x) : (∫ t, stretch x t) = x := by
  rw [stretch,MeasureTheory.integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_log',
    intervalIntegral.integral_const,integral_log_from_zero,smul_eq_mul]
  ring

variable {I : Type} [Fintype I] {F H : I → ℝ}

def Major (F H : I → ℝ) :=
  ∀ s : Finset I, ∃ σ : Equiv.Perm I, (∏ i ∈ s, F i) ≤ ∏ i ∈ s, H (σ i)

theorem Major.kernel (h : Major F H) (hH : 0 ≤ H) (t : ℝ) :
    (∑ i, stretch (F i) t) ≤ ∑ i, stretch (H i) t := by
  by_cases ht : 0 < t
  swap
  · have he (x : ℝ) : stretch x t = 0 :=
      Set.indicator_of_notMem (fun p : t ∈ Set.Ioc 0 x => ht p.1) _
    simp [he]
  let s := univ.filter (fun i => t ≤ F i)
  obtain ⟨σ,hσ⟩ := h s
  have hf (i : I) (hi : i ∈ s) : 0 < F i := ht.trans_le (mem_filter.mp hi).2
  have hp := prod_pos hf
  have hh (i : I) (hi : i ∈ s) : 0 < H (σ i) := by
    refine lt_of_le_of_ne (hH (σ i)) ?_
    intro he
    exact (hp.trans_le hσ).ne (prod_eq_zero hi he.symm).symm
  have he : (∑ i, stretch (F i) t) = ∑ i ∈ s, (log (F i) - log t) := by
    rw [show (∑ i, stretch (F i) t) = ∑ i ∈ s, stretch (F i) t from ?_]
    · exact sum_congr rfl fun i hi => Set.indicator_of_mem (show t ∈ Set.Ioc 0 (F i) from
        ⟨ht,(mem_filter.mp hi).2⟩) (fun u => log (F i) - log u)
    refine (sum_subset (subset_univ s) ?_).symm
    intro i hi hn
    exact Set.indicator_of_notMem (fun hp : t ∈ Set.Ioc 0 (F i) =>
      hn (mem_filter.mpr ⟨hi,hp.2⟩)) _
  have hs : (∑ i ∈ s, (log (F i)-log t)) ≤ ∑ i ∈ s, (log (H (σ i))-log t) := by
    rw [sum_sub_distrib,sum_sub_distrib,← log_prod (fun i hi => (hf i hi).ne'),
      ← log_prod (fun i hi => (hh i hi).ne')]
    exact sub_le_sub (log_le_log hp hσ) le_rfl
  rw [he,← Equiv.sum_comp σ (fun i => stretch (H i) t)]
  exact hs.trans ((sum_le_sum fun i hi => stretch_le (hh i hi) ht).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => stretch_nn _ _)))

theorem Major.sum (h : Major F H) (hF : 0 ≤ F) (hH : 0 ≤ H) :
    (∑ i, F i) ≤ ∑ i, H i := by
  have hf (i : I) (_ : i ∈ univ) := stretch_int (show 0 ≤ F i from hF i)
  have hh (i : I) (_ : i ∈ univ) := stretch_int (show 0 ≤ H i from hH i)
  have he := integral_mono (integrable_finsetSum univ hf) (integrable_finsetSum univ hh) (h.kernel hH)
  rw [integral_finsetSum _ hf,integral_finsetSum _ hh] at he
  simpa only [area (show 0 ≤ F _ from hF _),area (show 0 ≤ H _ from hH _)] using he

end
end Bethe.Cube
