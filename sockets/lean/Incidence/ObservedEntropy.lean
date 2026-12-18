module
public import Incidence.ObservedCounts

@[expose] public section
open Real Finset Filter Topology MeasureTheory
noncomputable section
namespace Profiles
open Sockets Selection
namespace Observed
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]

variable {T Q : Type} [Fintype Q] [Nonempty Q] [Fintype T] [DecidableEq T] {b : ℝ}
  (G : ∀ n, Ω n → Experiment T Q b) (P : Population T Q b)


/-- The probability spaces themselves need not be discrete. -/
theorem on_space (hG : ∀ n (f : Experiment T Q b → ℝ), Measurable (fun ω => f (G n ω))) (h : Counts μ G P) :
    ∃ x : T → Trial Q, P.update x = x ∧
      (∀ y, P.update y = y → P.score y ≤ P.score x) ∧
      ToConst μ (normalized G .divergence) (P.score x) ∧
      ToConst μ (normalized G .information) (P.conditional - P.score x) ∧
      ToConst μ (entropyRate G) (P.priorEntropy - (P.conditional - P.score x)) ∧
      Tendsto (fun n => ∫ ω, normalized G .information n ω ∂μ n) atTop
        (𝓝 (P.conditional - P.score x)) ∧
      Tendsto (fun n => ∫ ω, entropyRate G n ω ∂μ n) atTop
        (𝓝 (P.priorEntropy - (P.conditional - P.score x))) ∧
      (UI μ (reports G) → Tendsto (fun n => ∫ ω, normalized G .divergence n ω ∂μ n)
        atTop (𝓝 (P.score x))) := by
  obtain ⟨x,hx,ho,hd,hi,hu⟩ := h.limit
  have hc : 0 ≤ log (Fintype.card Q) := log_nonneg (by exact_mod_cast Fintype.card_pos (α:=Q))
  have bb := bounded_ui (μ:=μ) _ hc
  refine ⟨x,hx,ho,hd,hi,hu,?_,?_,?_⟩
  · exact expected (fun n => hG n (fun g => g.cost .information / (Fintype.card g.X:ℝ))) (fun _ => measurable_const)
      bb zero_lt_one (fun n x => by simpa [abs_of_nonneg hc] using! (h.bounded n x).1) hi
  · exact expected (fun n => hG n (fun g => g.residual / (Fintype.card g.X:ℝ))) (fun _ => measurable_const)
      bb zero_lt_one (fun n x => by simpa [abs_of_nonneg hc] using! (h.bounded n x).2) hu
  intro hUI
  refine expected (r:=reports G) (fun n => hG n (fun g => g.cost .divergence / (Fintype.card g.X:ℝ))) 
    (fun n => hG n (fun g => ((Fintype.card g.X:ℝ)+Fintype.card g.Y) / (Fintype.card g.X:ℝ)))
    hUI (show 0 < 4*b by linarith [P.ge]) ?_ hd
  intro n x
  have hp := h.positive n x
  have hn : 0 ≤ reports G n x := div_nonneg (add_nonneg hp.le (by positivity)) hp.le
  rw [normalized,abs_div,abs_of_pos hp,abs_of_nonneg hn,reports,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((G n x).plan.bound .divergence) hp.le

/-- With the laws of the observed count tables as the underlying spaces,
no separate measurability assumptions are necessary. -/
theorem observed [∀ n, DiscreteMeasurableSpace (Ω n)] (h : Counts μ G P) :
    ∃ x : T → Trial Q, P.update x = x ∧
      (∀ y, P.update y = y → P.score y ≤ P.score x) ∧
      ToConst μ (normalized G .divergence) (P.score x) ∧
      ToConst μ (normalized G .information) (P.conditional - P.score x) ∧
      ToConst μ (entropyRate G) (P.priorEntropy - (P.conditional - P.score x)) ∧
      Tendsto (fun n => ∫ ω, normalized G .information n ω ∂μ n) atTop
        (𝓝 (P.conditional - P.score x)) ∧
      Tendsto (fun n => ∫ ω, entropyRate G n ω ∂μ n) atTop
        (𝓝 (P.priorEntropy - (P.conditional - P.score x))) ∧
      (UI μ (reports G) → Tendsto (fun n => ∫ ω, normalized G .divergence n ω ∂μ n)
        atTop (𝓝 (P.score x))) :=
  on_space μ G P (fun _ _ _ _ => MeasurableSet.of_discrete) h

/-- On any probability space it is enough that the observed count tables
are measurable. For a countable table space this says each count event
is measurable. Conditional on the table, E gives the fixed-count model. -/
theorem from_counts {A : ℕ → Type} [∀ n, MeasurableSpace (A n)]
    [∀ n, DiscreteMeasurableSpace (A n)]
    (R : ∀ n, Ω n → A n) (hr : ∀ n, Measurable (R n))
    (E : ∀ n, A n → Experiment T Q b)
    (h : Counts μ (fun n ω => E n (R n ω)) P) :
    let G := fun n ω => E n (R n ω)
    ∃ x : T → Trial Q, P.update x = x ∧
      (∀ y, P.update y = y → P.score y ≤ P.score x) ∧
      ToConst μ (normalized G .divergence) (P.score x) ∧
      ToConst μ (normalized G .information) (P.conditional - P.score x) ∧
      ToConst μ (entropyRate G) (P.priorEntropy - (P.conditional - P.score x)) ∧
      Tendsto (fun n => ∫ ω, normalized G .information n ω ∂μ n) atTop
        (𝓝 (P.conditional - P.score x)) ∧
      Tendsto (fun n => ∫ ω, entropyRate G n ω ∂μ n) atTop
        (𝓝 (P.priorEntropy - (P.conditional - P.score x))) ∧
      (UI μ (reports G) → Tendsto (fun n => ∫ ω, normalized G .divergence n ω ∂μ n)
        atTop (𝓝 (P.score x))) := by
  refine on_space μ _ P ?_ h
  intro n f B _
  exact hr n (t:=(fun x => f (E n x)) ⁻¹' B) MeasurableSet.of_discrete
end Observed
end Profiles
