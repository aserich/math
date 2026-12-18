module
public import Bethe.Original

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {U : ℕ → Tree} {W L : ℝ}

/-- The degree mean of a weak limit is finite whenever the finite means
are eventually bounded. No prior integrability of the limit is needed. -/
theorem Local.finite_of_bounded (h : T.Local U W) (hn : ∀ n, (U n).FiniteMean)
    (hb : ∀ᶠ n in atTop, (U n).degreeMean ≤ L) : T.FiniteMean := by
  let g (d : ℕ) (v : T.V) := ENNReal.ofReal (T.low d v)
  have he (d : ℕ) : (∫ v, T.low d v ∂T.μ) ≤ L := by
    refine le_of_tendsto (h.low_limit d) ?_
    filter_upwards [hb] with n hh
    exact (integral_mono ((U n).low_int d) (hn n)
      (fun v => ((U n).low_le d v).1.2)).trans hh
  have hm (d) : Measurable (g d) := (T.low_m d).ennreal_ofReal
  have ha : Monotone g := by
    intro i j hij v
    apply ENNReal.ofReal_le_ofReal
    by_cases h : T.degree v ≤ i
    · simp [low,h,h.trans hij]
    exact (ite_eq_right h).trans_le (T.low_le j v).1.1
  have hz : 0 ≤ᵐ[T.μ] fun v => (T.degree v : ℝ) :=
    Eventually.of_forall fun _ => Nat.cast_nonneg _
  refine ⟨(meas_discrete (fun i : ℕ => (i:ℝ)) T.mdegree).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hz).mpr ?_⟩
  have hp (v : T.V) : ENNReal.ofReal (T.degree v:ℝ) = ⨆ d, g d v := by
    refine le_antisymm (le_trans ?_ (le_iSup (fun d => g d v) (T.degree v)))
      (iSup_le fun d => ENNReal.ofReal_le_ofReal (T.low_le d v).1.2)
    simp [g,low]
  simp_rw [hp]
  rw [lintegral_iSup hm ha]
  refine lt_of_le_of_lt (iSup_le fun d => ?_) (ENNReal.ofReal_lt_top (r:=L))
  rw [show (∫⁻ v, g d v ∂T.μ) = ENNReal.ofReal (∫ v, T.low d v ∂T.μ) from
    (ofReal_integral_eq_lintegral_ofReal (T.low_int d)
      (Eventually.of_forall fun v => (T.low_le d v).1.1)).symm]
  exact ENNReal.ofReal_le_ofReal (he d)

theorem UI.bound (hi : UI U) (hn : ∀ n, (U n).FiniteMean) :
    ∃ B, ∀ n, (U n).degreeMean ≤ B := by
  obtain ⟨d,hd⟩ := hi 1 one_pos
  refine ⟨1 + d,fun n => ?_⟩
  have hh : (∫ v, (U n).low d v ∂(U n).μ) ≤ (d:ℝ) := by
    simpa using integral_mono ((U n).low_int d) (integrable_const (d:ℝ))
      (fun v => ((U n).low_le d v).2)
  specialize hd n
  rw [high_eq (hn n)] at hd
  linarith

theorem Local.ui_limit (h : T.Local U W) (hn : ∀ n, (U n).FiniteMean)
    (hi : UI U) : T.FiniteMean ∧ Tendsto (fun n => (U n).degreeMean) atTop (𝓝 T.degreeMean) := by
  obtain ⟨_,hb⟩ := hi.bound hn
  have hm := h.finite_of_bounded hn (Eventually.of_forall hb)
  exact ⟨hm,h.mean_limit hm hn hi⟩

theorem Local.degree_lsc (h : T.Local U W) (hn : ∀ n, (U n).FiniteMean)
    (he : Tendsto (fun n => (U n).degreeMean) atTop (𝓝 L)) :
    T.FiniteMean ∧ T.degreeMean ≤ L := by
  have hm := h.finite_of_bounded hn (he.eventually (ge_mem_nhds (lt_add_one L)))
  refine ⟨hm,le_of_tendsto (Tree.low_limit hm) (Eventually.of_forall fun d =>
    le_of_tendsto_of_tendsto (h.low_limit d) he (Eventually.of_forall fun n => ?_))⟩
  exact integral_mono ((U n).low_int d) (hn n) (fun v => ((U n).low_le d v).1.2)

end
end Bethe.Tree
