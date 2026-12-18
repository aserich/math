module
public import Incidence.PriorEntropy
public import Incidence.InProbability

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


def nodes (n) (ω : Ω n) : ℝ := Fintype.card (G n ω).X
def reports (n) (ω : Ω n) := (nodes G n ω + Fintype.card (G n ω).Y) / nodes G n ω
def normalized (q : Quantity) (n) (ω : Ω n) := (G n ω).cost q / nodes G n ω
def entropyRate (n) (ω : Ω n) := (G n ω).residual / nodes G n ω

/-- Coordinatewise convergence of the two count tables and their first
moments in probability. Exact balance is part of each Experiment. -/
structure Counts : Prop where
  positive : ∀ n ω, 0 < nodes G n ω
  large : Tendsto (fun z : Σ n, Ω n => nodes G z.1 z.2) (likely μ) atTop
  owners : ∀ i, ToConst μ (fun n ω => count (G n ω).a i / nodes G n ω) (P.left.wt i)
  checks : ∀ i, ToConst μ (fun n ω => count (G n ω).r i / nodes G n ω) (P.right.wt i)
  unit_mass : P.left.amount = 1
  right_mass : ToConst μ (fun n ω => Fintype.card (G n ω).Y / nodes G n ω) P.right.amount
  edges : ToConst μ (fun n ω => Fintype.card (G n ω).S / nodes G n ω) P.left.slots

variable {μ G P}

omit [Nonempty Q] in
theorem aggregate {I : Type} {L : Filter I} (G : I → Experiment T Q b) {s : I → ℝ} (hs : ∀ n, 0 < s n)
    (P : Population T Q b)
    (ha : ∀ i, Tendsto (fun n => (count (G n).a i:ℝ) / s n) L (𝓝 (P.left.wt i)))
    (hr : ∀ i, Tendsto (fun n => (count (G n).r i:ℝ) / s n) L (𝓝 (P.right.wt i)))
    (hx : Tendsto (fun n => Fintype.card (G n).X / s n) L (𝓝 P.left.amount))
    (hy : Tendsto (fun n => Fintype.card (G n).Y / s n) L (𝓝 P.right.amount))
    (hk : Tendsto (fun n => Fintype.card (G n).S / s n) L (𝓝 P.left.slots)) :
    Approaches G hs L P := by
  refine ⟨P.left.tendsto ha ?_,P.right.tendsto hr ?_⟩
  · simp only [Stock.total_eq,Experiment.capacity]
    simp only [Experiment.left,Stock.of_amount]
    exact hx.add hk
  · have eq : P.left.slots = P.right.slots := by
      rw [← Stock.sum_quota,← Stock.sum_quota]
      exact sum_congr rfl fun l _ => P.balance l
    have e (n : I) : ((G n).right (hs n)).slots = Fintype.card (G n).S / s n := by
      rw [Experiment.right,Stock.of_slots,Fintype.card_congr (G n).plan.rows.number]
    simp only [Stock.total_eq,← eq,e]
    simp only [Experiment.right,Stock.of_amount]
    exact hy.add hk

omit [Nonempty Q] in
theorem Counts.weighted (h : Counts μ G P) :
    Approaches (fun z : Σ n, Ω n => G z.1 z.2) (fun z => h.positive z.1 z.2) (likely μ) P := by
  apply aggregate
  · intro i
    have hu := (likely_iff μ _ _).mpr (h.owners i)
    exact hu
  · intro i
    have hu := (likely_iff μ _ _).mpr (h.checks i)
    exact hu
  case hy =>
    have hu := (likely_iff μ _ _).mpr h.right_mass
    exact hu
  case hk =>
    have hu := (likely_iff μ _ _).mpr h.edges
    exact hu
  rw [h.unit_mass]
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun z => ?_)
  exact (div_self (h.positive _ _).ne').symm

omit [Fintype T] in
theorem Counts.bounded (h : Counts μ G P) (n : ℕ) (ω : Ω n) :
    |normalized G .information n ω| ≤ log (Fintype.card Q) ∧
    |entropyRate G n ω| ≤ log (Fintype.card Q) := by
  obtain ⟨hn,hu,hm⟩ := (G n ω).bounds
  have hp := h.positive n ω
  have ha := (sub_nonneg.mpr hu)
  rw [normalized,entropyRate,Experiment.residual,
    abs_of_nonneg (div_nonneg hn hp.le),abs_of_nonneg (div_nonneg ha hp.le),
    div_le_iff₀ hp,div_le_iff₀ hp,mul_comm]
  exact ⟨hu.trans hm,(sub_le_self _ hn).trans hm⟩

theorem Counts.limit (h : Counts μ G P) :
    ∃ x : T → Trial Q, P.update x = x ∧
      (∀ y, P.update y = y → P.score y ≤ P.score x) ∧
      ToConst μ (normalized G .divergence) (P.score x) ∧
      ToConst μ (normalized G .information) (P.conditional - P.score x) ∧
      ToConst μ (entropyRate G) (P.priorEntropy - (P.conditional - P.score x)) := by
  obtain ⟨x,hx,ho,hd,hi⟩ := Statement.limit _ _ h.large _ h.weighted
  refine ⟨x,hx,ho,(likely_iff μ _ _).mp hd,(likely_iff μ _ _).mp hi,
    (likely_iff μ _ _).mp ?_⟩
  simp only [entropyRate,Experiment.residual,sub_div]
  exact (P.prior_limit h.weighted).sub hi

end Observed
end Profiles
