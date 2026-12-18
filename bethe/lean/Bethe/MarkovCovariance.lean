module
public import Bethe.MarkovChain

@[expose] public section
namespace Bethe.Tree.Markov
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open GW Labels
variable {T : Tree} {c w a b t W : ℝ} {x : T.V → ℝ} {u : T.V → ℕ → ℝ}

variable {p q : ℝ}

variable (T : Tree) (c : ℝ) (u : T.V → ℕ → ℝ)


def pathSlope (v : T.V) : List ℕ → ℝ
  | [] => 1
  | i::l => T.slopeAt c u v i * pathSlope (T.move v i) l

variable {T c} (hc : 0 < c)
include hc

theorem pathSlope_nn (v : T.V) (l : List ℕ) : 0 ≤ pathSlope T c u v l := by
  induction l generalizing v with
  | nil => simp [pathSlope]
  | cons i l ih => exact mul_nonneg (dg_nn hc (T.hw _ _) _) (ih _)

theorem mean_diff (v : T.V) (hp : UnitProb p) (hq : UnitProb q) (l : List ℕ) :
    mean T c u v p l - mean T c u v q l = (p-q)*pathSlope T c u v l := by
  induction l generalizing v p q with
  | nil => rw [mean_root _ _ _ _ hp,mean_root _ _ _ _ hq,pathSlope,mul_one]
  | cons i l ih =>
    rw [mean_cons _ _ _ _ hp,mean_cons _ _ _ _ hq,pathSlope]
    have he := ih (T.move v i) (legal hc (T.hw v i) (T.flip u v i) true)
      (legal hc (T.hw v i) (T.flip u v i) false)
    rw [gap hc (T.hw _ _)] at he
    unfold step slopeAt
    linear_combination (p-q)*he

/-- Literal covariance, integrated over the common seed field. -/
theorem cov_eq (v : T.V) (hp : UnitProb p) (l : List ℕ) :
    covariance T c u v p l = p*(1-p)*pathSlope T c u v l := by
  rw [covariance,mean_root _ _ _ _ hp]
  cases l with
  | nil => rw [joint_root _ _ _ _ hp,mean_root _ _ _ _ hp,pathSlope]; ring
  | cons i l =>
    rw [joint_cons _ _ _ _ hp,mean_cons _ _ _ _ hp,pathSlope]
    have he := mean_diff u hc (T.move v i) (legal hc (T.hw v i) (T.flip u v i) true)
      (legal hc (T.hw v i) (T.flip u v i) false) l
    rw [gap hc (T.hw _ _)] at he
    unfold step slopeAt
    linear_combination (p*(1-p))*he

theorem cov_nn (v : T.V) (hp : UnitProb p) (l : List ℕ) :
    0 ≤ covariance T c u v p l := by
  rw [cov_eq u hc _ hp]
  exact mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2)) (pathSlope_nn u hc _ _)

end
end Bethe.Tree.Markov
