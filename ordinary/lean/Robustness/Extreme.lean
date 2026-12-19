module
public import Robustness.Second

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


/-! A maximum over a rectangular family of dependent statistics.
The first moment is governed by coefficient two, and two overlapping
statistics have joint coefficient five. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l : ℕ} {f : Grid l → Ω → ℝ} {h L z : ℝ}

structure ArrayTests (μ : Measure Ω) (f : Grid l → Ω → ℝ) (h L : ℝ) : Prop where
  single : ∀ i, Triple μ (f i) (slope h) h L
  joint : ∀ i j, i ≠ j → (i.1 = j.1 ∨ i.2 = j.2) →
    Laplace μ (fun x => f i x + f j x) (slope h) 5 h L
  separate : ∀ i j, i.1 ≠ j.1 → i.2 ≠ j.2 → IndepFun (f i) (f j) μ

theorem ArrayTests.bound (M : ArrayTests μ f h L)
    (hp : 0 < h) (hb : h ≤ 1/32) (hl : 0 ≤ L) (i j : Grid l) :
    (∫ x, credit μ (f i) (slope h) h L x * credit μ (f j) (slope h) h L x ∂μ) ≤
      envelope (exp L) (loss h L) i j := by
  unfold envelope
  have ht := loss_pos h L
  have hh := mul_nonneg (exp_pos L).le ht.le
  by_cases e : i = j
  · subst j
    apply ((M.single i).diagonal hp hb hl).trans
    simp only [ite_true]
    linarith only [hh]
  rw [ite_eq_right e,add_zero]
  by_cases s : i.1 = j.1 ∨ i.2 = j.2
  · apply ((M.single i).shared (M.single j) (M.joint i j e s) hp hb hl).trans
    rcases s with s | s
    · rw [ite_eq_left s]
      split <;> linarith only [hh]
    · rw [ite_eq_left s]
      split <;> linarith only [hh]
  · push Not at s
    rw [ite_eq_right s.1,ite_eq_right s.2,add_zero,add_zero]
    exact (M.single i).independent (M.single j) (M.separate i j s.1 s.2) hp hb hl

theorem ArrayTests.extreme [IsProbabilityMeasure μ] (M : ArrayTests μ f h L)
    (hp : 0 < h) (hb : h ≤ 1/32) (hz : 16*h ≤ z) (hl : 0 ≤ L)
    (hs : 0 < l) (hn : exp L ≤ 3*(l:ℝ)) :
    μ.real {x | ¬ ∃ i, 4*(1-z)*L < f i x} ≤ 19*loss h L := by
  refine le_trans ?_ (rectangle (μ:=μ) (fun i => credit μ (f i) (slope h) h L)
    hs (exp_pos L).le hn (loss_pos h L).le
    (fun i => credit_meas _ (M.single i).meas _ _ _)
    (fun i => (M.single i).integrable)
    (fun i j => (M.single i).product (M.single j) hp hb hl)
    (fun i => (M.single i).mean.1) (M.bound hp hb hl))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  apply sum_eq_zero
  intro i _
  exact le_antisymm (le_of_not_gt fun hw => hx ⟨i,(M.single i).detect hp hz hl hw⟩)
    (credit_bounds _ _ _ _ _ _).1

theorem loss_tendsto (hp : 0 < h) :
    Tendsto (fun n : ℕ => 19*loss h (log n)) atTop (𝓝 0) := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hs : Tendsto (fun n : ℕ => -h^2 * log n) atTop atBot :=
    hl.const_mul_atTop_of_neg (neg_neg_of_pos (pow_pos hp 2))
  simpa only [mul_zero,Function.comp_def,loss] using (tendsto_exp_atBot.comp hs).const_mul (19:ℝ)


end
end RowLP.Stability

