module

public import MultiView.Basic

@[expose] public section

/-! Three-view scores. No distributional assumptions occur in this file. -/

namespace MultiView

noncomputable section

/-- Three-view transform used in the objective, equation (1). -/
def score (A s : ℝ) : ℝ := max 0 (max (s / 2 - A / 8) (2 * s / 3 - 2 * A / 9))

/-- Downward fluctuation cost of an observation from the true matching. -/
def down (A s : ℝ) : ℝ := max 0 (max ((A - s) / 2 - A / 8) ((A - s) / 3 - A / 18))

theorem score_nonneg (A s : ℝ) : 0 ≤ score A s := le_max_left _ _
theorem down_nonneg (A s : ℝ) : 0 ≤ down A s := le_max_left _ _

/-- (4) for a two-block split. -/
theorem split_two (A s : ℝ) : A / 4 ≤ score A s + down A s := by
  have h1 : s/2 - A/8 ≤ score A s := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : (A-s)/2 - A/8 ≤ down A s := le_trans (le_max_left _ _) (le_max_right _ _)
  linarith

/-- (4) for a three-block split. -/
theorem split_three (A s : ℝ) : A / 3 ≤ score A s + 2 * down A s := by
  have h1 : 2*s/3 - 2*A/9 ≤ score A s := le_trans (le_max_right _ _) (le_max_right _ _)
  have h2 : (A-s)/3 - A/18 ≤ down A s := le_trans (le_max_right _ _) (le_max_right _ _)
  linarith

/-- The four inequalities required of the true scores by the combinatorial proof.
    a, b, d stand for the scores of the true pairs 12, 13, 23. -/
structure Losses (a b d c δ : ℝ) : Prop where
  missing12 : c + δ ≤ b + d
  missing13 : c + δ ≤ a + d
  missing23 : c + δ ≤ a + b
  singles : 2 * (c + δ) ≤ a + b + d

/-- A deterministic version of (6) from three pair-cut bounds. -/
theorem cut_losses (A B D s t u L δ : ℝ)
    (hab : 4*(L+δ) ≤ A+B) (had : 4*(L+δ) ≤ A+D) (hbd : 4*(L+δ) ≤ B+D) :
    Losses (score A s) (score B t) (score D u)
      (L - (down A s + down B t + down D u)) δ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [split_two B t, split_two D u, down_nonneg A s]
  · linarith [split_two A s, split_two D u, down_nonneg B t]
  · linarith [split_two A s, split_two B t, down_nonneg D u]
  · linarith [split_three A s, split_three B t, split_three D u]

end
end MultiView
