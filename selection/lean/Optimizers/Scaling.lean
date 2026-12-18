module
public import Optimizers.Contraction

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

theorem log_slope (y : ℝ) :
    Tendsto (fun u : ℝ => u⁻¹ * log (1+u*y)) (𝓝[≠] 0) (𝓝 y) := by
  have hd : HasDerivAt (fun u : ℝ => log (1+u*y)) y 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const y).const_add (1:ℝ)).log (by simp)
  simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd

theorem floor_scale {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (ht : Tendsto x atTop (𝓝 0)) (hr : 0 ≤ r) :
    Tendsto (fun n => (⌊r/x n⌋₊:ℝ)*x n) atTop (𝓝 r) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n => r-x n) atTop (𝓝 r) from
      by simpa using (tendsto_const_nhds (x:=r)).sub ht) tendsto_const_nhds ?_ ?_
  · intro n
    have hl := (div_lt_iff₀ (hx n)).mp (Nat.lt_floor_add_one (r/x n))
    dsimp
    linarith
  · intro n
    exact (le_div_iff₀ (hx n)).mp (Nat.floor_le (div_nonneg hr (hx n).le))

omit [Fintype Q] in
theorem scale_to (M : AddSubmonoid (Q → ℝ)) (v : Q → ℝ) {x : ℕ → ℝ}
    (hx : ∀ n, 0 < x n) (ht : Tendsto x atTop (𝓝 0))
    (hv : ∀ n, (fun i => log (1+x n*v i)) ∈ M) (hr : 0 ≤ r) :
    r • v ∈ M.topologicalClosure := by
  let f := fun n => ⌊r / x n⌋₊ • (fun i => log (1+x n*v i))
  have hs : Tendsto x atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨ht,Eventually.of_forall fun n => (hx n).ne'⟩
  suffices hh : Tendsto f atTop (𝓝 (r • v)) from M.isClosed_topologicalClosure.mem_of_tendsto
    hh (Eventually.of_forall fun n => M.le_topologicalClosure (M.nsmul_mem (hv n) _))
  apply tendsto_pi_nhds.mpr
  intro i
  refine ((floor_scale hx ht hr).mul ((log_slope (v i)).comp hs)).congr' ?_
  filter_upwards with n
  have hn := (hx n).ne'
  simp only [Function.comp_apply,f, Pi.smul_apply]
  rw [nsmul_eq_mul]
  field_simp

variable [Nonempty Q] {θ : ℝ}

theorem Stable.ray (g : Stable μ L θ b) (h : Reached (av μ) p)
    (hta : 0 < θ^2) (htb : θ^2 < 1) (hr : 0 ≤ r) :
    r • direction p ∈ (logs L).topologicalClosure := by
  refine scale_to _ _ (x:=fun n => (θ^2)^(n+1)) (fun n => pow_pos hta _) ?_ (g.report_sequence h) hr
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one hta.le htb).comp (tendsto_add_atTop_nat 1)

end
end Selection.Optimizers
