module
public import Profiles.GraphLimit

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
namespace Statement

variable {T Q : Type} [Fintype Q] [Nonempty Q] [Fintype T] [DecidableEq T] {b : ℝ}

/-- The two costs average over uniform tag-preserving bijections.
    A stock is any nonnegative family summable against one plus the
    degree. Common likelihood bound b, finite tags and finite labels.
    No assumed convergence of optimizers or of the finite graph laws. -/
theorem limit {Z : Type} {L : Filter Z} (G : Z → Experiment T Q b)
    {s : Z → ℝ} (hs : ∀ z, 0 < s z) (hlarge : Tendsto s L atTop)
    (P : Population T Q b) (hg : Approaches G hs L P) :
    ∃ x : T → Trial Q, P.update x = x ∧
      (∀ y, P.update y = y → P.score y ≤ P.score x) ∧
      Tendsto (fun z => (G z).cost .divergence / s z) L (𝓝 (P.score x)) ∧
      Tendsto (fun z => (G z).cost .information / s z) L (𝓝 (P.conditional - P.score x)) := by
  obtain ⟨x,hx⟩ := P.attained
  exact ⟨x,hx.1,hx.opt.2,Population.limit hg hlarge hx.opt .divergence,
    Population.limit hg hlarge hx.opt .information⟩

/-- Equivalent usable hypotheses for a sequence, stated directly as
    convergence of individual type counts and aggregate first moments. -/
theorem profiles (G : ℕ → Experiment T Q b) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hlarge : Tendsto s atTop atTop) (P : Population T Q b)
    (ha : ∀ i, Tendsto (fun n => (count (G n).a i:ℝ) / s n) atTop (𝓝 (P.left.wt i)))
    (hr : ∀ i, Tendsto (fun n => (count (G n).r i:ℝ) / s n) atTop (𝓝 (P.right.wt i)))
    (hx : Tendsto (fun n => Fintype.card (G n).X / s n) atTop (𝓝 P.left.amount))
    (hy : Tendsto (fun n => Fintype.card (G n).Y / s n) atTop (𝓝 P.right.amount))
    (hk : Tendsto (fun n => Fintype.card (G n).S / s n) atTop (𝓝 P.left.slots)) :
    ∃ x : T → Trial Q, P.update x = x ∧
      (∀ y, P.update y = y → P.score y ≤ P.score x) ∧
      Tendsto (fun n => (G n).cost .divergence / s n) atTop (𝓝 (P.score x)) ∧
      Tendsto (fun n => (G n).cost .information / s n) atTop (𝓝 (P.conditional - P.score x)) := by
  apply limit G hs hlarge P
  refine ⟨P.left.tendsto ha ?_,P.right.tendsto hr ?_⟩
  · simp only [Stock.total_eq,Experiment.capacity]
    simp only [Experiment.left,Stock.of_amount]
    exact hx.add hk
  · have eq : P.left.slots = P.right.slots := by
      rw [← Stock.sum_quota,← Stock.sum_quota]
      exact sum_congr rfl fun l _ => P.balance l
    have e (n : ℕ) : ((G n).right (hs n)).slots = Fintype.card (G n).S / s n := by
      rw [Experiment.right,Stock.of_slots,Fintype.card_congr (G n).plan.rows.number]
    simp only [Stock.total_eq,← eq,e]
    simp only [Experiment.right,Stock.of_amount]
    exact hy.add hk

end Statement

end
end Profiles

