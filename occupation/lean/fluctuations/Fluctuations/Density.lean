module
public import Fluctuations.Finite

@[expose] public section
namespace Occupy.Product
open Real Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
noncomputable section
variable {d k r s h L M : ℕ}

/-- The first L likelihood factors for lengths strictly above h. -/
def part (d k h L : ℕ) (ω : Paths) := likelihood d k h L (takeFirst L ω)
def cost (d k h L : ℕ) := ∑ i : Fin L, signal k (h+i.val+1)^2 * means d k h L i
def norm2 (d k h L : ℕ) := exp (cost d k h L)

theorem part_zero (d k h : ℕ) (ω : Paths) : part d k h 0 ω = 1 := by
  simp [part,likelihood]

theorem part_pos (hk : 3 ≤ k) (d h L : ℕ) (ω : Paths) : 0 < part d k h L ω :=
  mul_pos (exp_pos _) (prod_pos fun _ _ => pow_pos (signal_pos hk (Nat.succ_pos _)) _)

theorem norm2_eq (d k h L : ℕ) :
    norm2 d k h L = budget d k (h+L) / budget d k h := by
  rw [norm2,budget,budget,← exp_sub]
  congr 1
  unfold cost activity means sqSignal
  rw [sum_range_add,sum_range (n:=L)]
  ring

theorem norm2_step (d k h L : ℕ) :
    norm2 d k h (L+1) = norm2 d k h L *
      exp (sqSignal k (h+L+1) * intensity d k 1 (h+L+1)) := by
  rw [norm2,norm2,cost,cost,Fin.sum_univ_castSucc,exp_add]
  rfl

theorem norm2_mono (hk : 3 ≤ k) (hd : 2 ≤ d) (h : ℕ) : Monotone (norm2 d k h) := by
  apply monotone_nat_of_le_succ
  intro L
  rw [norm2_step]
  exact le_mul_of_one_le_right (exp_pos _).le (Real.one_le_exp_iff.mpr
    (mul_nonneg (sq_nonneg _) (intensity_nn hd hk _)))

theorem norm2_limit (P : Params r s d) (sub : (d:ℝ) < critical r s) (h : ℕ) :
    Tendsto (norm2 d (r+s) h) atTop (𝓝 (secondLimit r s d / budget d (r+s) h)) := by
  have ht : Tendsto (fun L : ℕ => h+L) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) tendsto_id
  rw [funext (norm2_eq d (r+s) h)]
  exact ((budget_limit P sub).comp ht).div_const _

variable {μ : Measure Paths} [IsProbabilityMeasure μ]

theorem mean_part (hμ : HasCounts μ d k h) (hd : 2 ≤ d) (hk : 3 ≤ k) (L : ℕ) :
    Integrable (part d k h L) μ ∧ (∫ ω, part d k h L ω ∂μ) = 1 := by
  unfold part likelihood
  refine ⟨?_,?_⟩
  · exact (finite_mean hμ hd hk _ (fun i => (signal_pos hk (Nat.succ_pos _)).le) _).1
  have hc := (finite_mean hμ hd hk (fun i : Fin L => 1+signal k (h+i.val+1))
    (fun i => (signal_pos hk (Nat.succ_pos _)).le)
    (-(∑ i, signal k (h+i.val+1) * means d k h L i))).2
  simpa only [add_sub_cancel_left,neg_add_cancel,Real.exp_zero] using hc

theorem square_part (hμ : HasCounts μ d k h) (hd : 2 ≤ d) (hk : 3 ≤ k) (L : ℕ) :
    Integrable (fun ω => (part d k h L ω)^2) μ ∧
    (∫ ω, (part d k h L ω)^2 ∂μ) = norm2 d k h L := by
  let t (i : Fin L) := signal k (h+i.val+1)
  have he (ω : Paths) : (part d k h L ω)^2 =
      exp (-(2 * ∑ i, t i * means d k h L i)) *
      ∏ i : Fin L, ((1+t i)^2)^(takeFirst L ω i) := by
    rw [part,likelihood,mul_pow,← prod_pow,sq (exp _),← exp_add]
    refine congrArg₂ (· * ·) (congrArg exp ?_) (prod_congr rfl fun i _ => ?_)
    · unfold t; ring
    · unfold t
      rw [← pow_mul,← pow_mul,Nat.mul_comm]
  simp_rw [he]
  have hr := finite_mean hμ hd hk (fun i : Fin L => (1 + t i)^2) (fun _ => sq_nonneg _)
    (-(2 * ∑ i, t i * means d k h L i))
  refine ⟨hr.1, hr.2.trans ?_⟩
  rw [norm2,cost,mul_sum,← sum_neg_distrib,← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun i _ => by unfold t;ring)

end
end Occupy.Product
