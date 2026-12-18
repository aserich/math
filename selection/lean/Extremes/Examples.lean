module
public import Extremes.ChargeBounds

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


def nextLaw := response prior rates (1/3) 0

theorem ignorance :
    nextLaw (pureLaw prior) = pureLaw prior ∧
    (∀ μ, nextLaw μ = μ → Below (pureLaw prior) μ) ∧
    entropyValue rates (1/3) (pureLaw prior) < 0.000022 * log 2 := by
  have hh : Bary prior (nextLaw (pureLaw prior)) :=
    update_fair nn (by norm_num) _
  have hs : strength (nextLaw (pureLaw prior)) ≤ 0 := by
    refine le_trans (strength_next legal total ok none.mean (by norm_num : (0:ℝ) ≤ 1/3)) ?_
    have h : strength (pureLaw prior) = 0 := none.strength
    norm_num [h,degree]
  refine ⟨(none.dominates hh hs).antisymm hh.bottom,?_,?_⟩
  · intro μ hm
    have h : Bary prior (nextLaw μ) := update_fair nn (by norm_num) _
    rw [hm] at h
    exact h.bottom
  · rw [entropyValue,none.eval entropy entropy_ct,uniform_entropy,rates,
      factor_loss legal none ok,cost]
    norm_num
    linarith [information_ge]

theorem intermediate :
    ∃ μ, nextLaw μ = μ ∧ 0.01353 * log 2 < entropyValue rates (1/3) μ := by
  have hs : strength (nextLaw half) ≤ 1 - 0.51158 := by
    refine le_trans (strength_next legal total ok halfway.mean (by norm_num : (0:ℝ) ≤ 1/3)) ?_
    rw [show strength half = 1/2 from halfway.strength]
    exact sub_le_sub_left first_exp.le _
  have hh : Below (nextLaw half) half :=
    halfway.dominates (update_fair nn (by norm_num) _) (show strength (nextLaw half) ≤ 1/2 by linarith)
  obtain ⟨μ,hμ,h⟩ := reward_comparison nn (by norm_num : (0:ℝ) ≤ 1/3) halfway.mean hh
  refine ⟨μ,hμ,lt_of_lt_of_le ?_ h⟩
  have hs' := (entropy_strength (nextLaw half))
  have he : log 2 * 0.51158 ≤ av (nextLaw half) entropy :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith : 0.51158 ≤ 1 - strength (nextLaw half))
      (by linarith [log_two_gt_d9] : 0 ≤ log 2)) hs'
  change _ < av (nextLaw half) entropy - (1/3) * batch (av half) 15 (dependence (interactionRate signal blocks))
  rw [factor_loss legal halfway ok,cost]
  norm_num
  linarith [information_le,log_two_gt_d9]


theorem informed :
    ∃ ν, Tendsto (fun n : ℕ => nextLaw^[n] reveal) atTop (𝓝 ν) ∧ nextLaw ν = ν ∧
      (∀ μ, nextLaw μ = μ → Below μ ν) ∧ entropyValue rates (1/3) ν < 0.011 * log 2 := by
  obtain ⟨ν,hν,hf,hu⟩ := upper_limit nn (by norm_num : (0:ℝ) ≤ 1/3)
  refine ⟨ν,hν,hf,hu,?_⟩
  let x := fun n : ℕ => nextLaw^[n] reveal
  have hx (n : ℕ) : Bary prior (x n) ∧ av (x n) spread ≤ 0.01 := by
    induction n with
    | zero =>
      refine ⟨fully.mean,?_⟩
      change av reveal spread ≤ _
      have ha (b : Bool) : spread (atom b) = 0 := by
        rw [spread_eq]
        cases b <;> norm_num [mag_atom,spin]
      rw [fully.eval spread spread_ct,ha,ha]
      norm_num
    | succ n ih =>
      rw [show x (n+1) = nextLaw (x n) by apply Function.iterate_succ_apply']
      refine ⟨update_fair nn (by norm_num) _,?_⟩
      exact le_trans (spread_next legal total ok ih.1 (by norm_num)) (last_exp ih.2).le
  have hm : av ν spread ≤ 0.01 := le_of_tendsto
    (((av_ct spread_ct).tendsto _).comp hν) (Eventually.of_forall fun n => (hx n).2)
  exact lt_of_le_of_lt (ceiling nn (by norm_num) ν) (by linarith [log_two_gt_d9])
end
end Selection.Extremes
