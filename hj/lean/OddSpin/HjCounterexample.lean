module

public import OddSpin.HjLift

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

variable {K : ℕ} [NeZero K] {N : ℕ} {b : ℝ} {f : ℝ → PointK K → ℝ}

theorem projected_subsolution (hb : Small b) (hf : GridSubsolution b f) (h0 : StartsAt b f) :
    Subsolution b (chart K b hb) f := by
  refine ⟨hf.cont,?_,?_⟩
  · obtain ⟨L,hL,hB⟩ := hf.bounded
    let D := chart K b hb
    let c := priorLog b-(2+b^2)/rho b + log 2
    let A := 1+|c|+1/rho b+3*L
    have hr := hb.rho_pos
    have hp : 0 < 1/rho b := by positivity
    have ha : 1 ≤ A := by unfold A;linarith [abs_nonneg c]
    refine ⟨A,ha,?_⟩
    intro t ht ht' q
    have hw := (initial_from_recursion hb h0).left q
    change f 0 q ≤ c+D.x q/rho b at hw
    have hl := hB t ht q
    have he := mul_le_mul_of_nonneg_left ht' hL
    have hs : D.x q ≤ D.size q := by
      unfold Projection.size;linarith [D.yp q,D.zp q]
    have h1 := mul_le_mul_of_nonneg_right hs hp.le
    have h2 := mul_le_mul_of_nonneg_left (D.large q)
      (by positivity : 0 ≤ 1+|c|+3*L)
    rw [show D.x q*(1/rho b) = D.x q/rho b by ring] at h1
    change _ ≤ A*D.size q
    unfold A
    linarith [le_abs_self c]
  · intro τ t hτ ht q φ d u v w hc hd hx hy hz hu hv hw hmax
    have hs : ContDiffAt ℝ 2 (φ ∘ reduceK b) (t,diagonal q) :=
      ContDiffAt.comp _ hc (reduce_cts _)
    have h := hf.viscosity τ t hτ ht q _ d (vector b u v w) hs hd
      (reduced_gradient _ hx hy hz) (vector_inc hb hu hv hw) hmax
    simpa only [ham_vector hb] using h

/-- Finite-size disproof for any grid solution with the specified initial
    Gaussian power means and the required viscosity test. -/
theorem six_state_counterexample (hb : Small b) (hN : 0 < N)
    (hf : GridSubsolution b f) (h0 : StartsAt b f) :
    f 1 (originK K) + b^2/100 ≤ freeEnergy N b :=
  grid_gap hb hN (projected_subsolution hb hf h0) h0

theorem limit_counterexample (hb : Small b)
    (F : (n : ℕ) → ℝ → PointK (n+1) → ℝ)
    (hf : ∀ n, GridSubsolution b (F n)) (h0 : ∀ n, StartsAt b (F n))
    {a c : ℝ} (ha : Tendsto (fun n => F n 1 (originK (n+1))) atTop (𝓝 a))
    (hc : Tendsto (fun n => freeEnergy n b) atTop (𝓝 c)) : a < c :=
  strict_limits hb ha hc fun n hn => six_state_counterexample hb hn (hf n) (h0 n)

/-- In particular, even equality of the two limits at one specified set of
    parameter values is incompatible with the finite-grid equation. -/
theorem no_common_limit
    (F : (n : ℕ) → ℝ → PointK (n+1) → ℝ)
    (hf : ∀ n, GridSubsolution (1/1000000) (F n))
    (h0 : ∀ n, StartsAt (1/1000000) (F n)) :
    ¬ ∃ a : ℝ, Tendsto (fun n => F n 1 (originK (n+1))) atTop (𝓝 a) ∧
      Tendsto (fun n => freeEnergy n (1/1000000)) atTop (𝓝 a) := by
  rintro ⟨a,ha,hc⟩
  exact lt_irrefl a (limit_counterexample ⟨by norm_num,le_rfl⟩ F hf h0 ha hc)

end
end OddSpin.HJ

