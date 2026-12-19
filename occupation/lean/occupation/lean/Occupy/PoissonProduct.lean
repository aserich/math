module
public import Occupy.Average

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Rectangular partial sums suffice for a nonnegative product. -/
theorem sum_independent (p : I → ℕ → ℝ) (s : I → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hs : ∀ i, HasSum (p i) (s i)) :
    HasSum (fun x : I → ℕ => ∏ i, p i (x i)) (∏ i, s i) := by
  let B (n : ℕ) := Fintype.piFinset (fun _ : I => range n)
  have he (S : Finset (I → ℕ)) : ∀ᶠ n in atTop, S ⊆ B n := by
    refine S.eventually_all.mpr fun x _ => ?_
    have h : ∀ᶠ n : ℕ in atTop, ∀ i, x i < n :=
      eventually_all.mpr fun i => eventually_gt_atTop _
    exact h.mono fun _ hn => Fintype.mem_piFinset.mpr fun i => mem_range.mpr (hn i)
  have ht : Tendsto (fun n => ∑ x ∈ B n, ∏ i, p i (x i)) atTop (𝓝 (∏ i, s i)) := by
    simp only [B,← prod_univ_sum (κ:=fun _ : I => ℕ) _ p]
    exact tendsto_finsetProd _ fun i _ => (hs i).tendsto_sum_nat
  refine hasSum_of_isLUB_of_nonneg _ (fun x => prod_nonneg fun i _ => hp i _) ⟨?_,?_⟩
  · rintro _ ⟨S,rfl⟩
    exact le_of_tendsto_of_tendsto tendsto_const_nhds ht
        ((he S).mono fun _ h => sum_le_sum_of_subset_of_nonneg h fun _ _ _ =>
          prod_nonneg fun i _ => hp i _)
  · intro y hy
    exact le_of_tendsto ht (Eventually.of_forall fun n => hy ⟨B n,rfl⟩)

def poisson (a : ℝ) (j : ℕ) := exp (-a) * (a^j / j.factorial)
def independent (a : I → ℝ) (x : I → ℕ) := ∏ i, poisson (a i) (x i)

theorem poisson_nn {a : ℝ} (ha : 0 ≤ a) (j : ℕ) : 0 ≤ poisson a j := by
  unfold poisson
  positivity

theorem poisson_test (a t : ℝ) :
    HasSum (fun j => poisson a j * t^j) (exp ((t-1)*a)) := by
  have h : HasSum (fun j : ℕ => (a*t)^j / j.factorial) (exp (a*t)) := by
    have hg := (Real.summable_pow_div_factorial (a*t)).hasSum
    rwa [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  rw [show (t-1)*a = -a+a*t by ring,exp_add]
  exact (h.mul_left (exp (-a))).congr_fun fun j => by
    rw [poisson,mul_pow]
    ring

theorem independent_test {a t : I → ℝ} (ha : ∀ i, 0 ≤ a i) (ht : ∀ i, 0 ≤ t i) :
    HasSum (fun x => independent a x * ∏ i, t i ^ x i) (exp (∑ i, (t i-1)*a i)) := by
  rw [exp_sum]
  simp only [independent,← prod_mul_distrib]
  exact sum_independent (fun i j => poisson (a i) j * t i ^ j) _
    (fun i j => mul_nonneg (poisson_nn (ha i) j) (pow_nonneg (ht i) _))
    (fun i => poisson_test _ _)

theorem independent_total {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) :
    HasSum (independent a) 1 := by
  simpa using independent_test ha (t:=fun _ => 1) (fun _ => zero_le_one)
end
end Occupy
