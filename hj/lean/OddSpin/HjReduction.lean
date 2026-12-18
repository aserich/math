module

public import OddSpin.HjModel

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

variable {N : ℕ} {b : ℝ}

theorem integrate_sign (x : ℝ) :
    (∑ e : Bool, exp (x*phase e)/2) = Real.cosh x := by
  simp [phase,Real.cosh_eq]
  ring

theorem signs_integrated (hb : Small b) (hN : 0 < N) (a : Pattern N) (w : Disorder N) :
    ∑ s : Choice a, mass b ⟨a,s⟩ w = exp (BlockValues b (actual b hN) a w) := by
  simp_rw [factor_mass hb hN a]
  rw [← Finset.mul_sum,← Fintype.prod_sum
    (fun j e => exp (dot (column b a) (w.2 (loc a j))*phase e)/2)]
  simp_rw [integrate_sign]
  unfold BlockValues logPattern logWeight
  conv_rhs => rw [exp_add,exp_sum,actual_first hb hN]
  simp_rw [Real.exp_log (field_pos _ _),field,actual_second hb hN]

theorem model_eq (hb : Small b) (hN : 0 < N) :
    freeEnergy N b = physical b (actual b hN) := by
  unfold freeEnergy physical fullLog
  have he (w : Disorder N) :
      ∑ s : Spins N, mass b s w = ∑ a : Pattern N, exp (BlockValues b (actual b hN) a w) := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun a _ => signs_integrated hb hN a w
  simp_rw [he]

/-- Every size, with a specified disorder law, coefficients and spin sum. -/
theorem six_lower (hb : Small b) (hN : 0 < N) :
    priorLog b-1-b^2/256 ≤ freeEnergy N b := by
  rw [model_eq hb hN]
  exact physical_bound hb hN _

end
end OddSpin.HJ

