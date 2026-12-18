module
public import Bethe.SharpIntegral

@[expose] public section
namespace Bethe.Paper
noncomputable section
open Graph Real
open scoped Classical

variable {G : Graph} (M : Model G) {W : ℝ} {d R g : ℕ}

/-- Proposition 14. Here improvedC depends only on the multiplicity and weight cap.
The degree-free denominator is R² below two and R √R at two. -/
theorem rates (hr : 0 < R) :
    0 ≤ M.pressure - M.bethe ∧
    (G.bounded d → M.pressure - M.bethe ≤ upperC d M.c *
      ((1/(R:ℝ)) ^ (1/4:ℝ) + G.cyclicN (2*R+6)/G.n)) ∧
    (M.c ≤ 1 → 0 ≤ W → M.Capped W → M.pressure - M.bethe ≤ improvedC M.c W *
      (1/((R:ℝ)*(if M.c < 1 then (R:ℝ) else sqrt R)) + G.cyclicN R/G.n)) := by
  rw [cyclicN_eq,cyclicN_eq]
  exact ⟨sub_nonneg.mpr M.lower_bound,fun hd => sub_le_iff_le_add'.mpr (M.sharp_upper hd hr).1,
    fun hc hW hw => M.sharp_free hc hW hw hr⟩

theorem rates_girth (hg : 3 ≤ g) (ht : ∀ n, G.Cycle n → g ≤ n) :
    0 ≤ M.pressure - M.bethe ∧
    (G.bounded d → M.pressure - M.bethe ≤
      3 * (upperC d M.c + log (1+M.c)) * (1/(g:ℝ))^(1/4:ℝ)) ∧
    (M.c ≤ 1 → 0 ≤ W → M.Capped W → M.pressure - M.bethe ≤
      49 * improvedC M.c W * (1/((g:ℝ)*(if M.c < 1 then (g:ℝ) else sqrt g)))) := by
  have hs := girth_iff.mpr ht
  exact ⟨sub_nonneg.mpr M.lower_bound,fun hd => M.sharp_girth hd hg hs,
    fun hc hW hw => M.sharp_free_girth hc hW hw hg hs⟩

end
end Bethe.Paper
