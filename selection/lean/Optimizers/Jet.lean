module
public import Optimizers.Determination
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

/-- Derivatives of the Poisson score up to nonzero scalar multiples. -/
def jet : ℕ → ℝ → ℝ
  | 0 => phi
  | 1 => log
  | n+2 => fun x => (x⁻¹)^(n+1)

def factor : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n+2 => -((n:ℝ)+1)

theorem factor_ne (i : ℕ) : factor i ≠ 0 := by
  match i with
  | 0 | 1 => exact one_ne_zero
  | n+2 => simp only [factor,neg_ne_zero]; positivity

theorem jet_deriv (i : ℕ) (h : 0 < t) :
    HasDerivAt (jet i) (factor i * jet (i+1) t) t := by
  have he := hasDerivAt_id' t
  match i with
  | 0 =>
    have hd := ((he.mul (hasDerivAt_log h.ne')).sub he).add_const 1
    convert hd using 1
    · rfl
    simp [factor,jet,h.ne']
  | 1 => simpa [factor,jet] using hasDerivAt_log h.ne'
  | n+2 =>
    have hd := (he.inv h.ne').pow (n+1)
    convert hd using 1
    · rfl
    simp only [factor,jet,Nat.add_sub_cancel,Nat.cast_succ,Pi.inv_apply]
    ring

theorem jet_ct (i : ℕ) (h : 0 < t) : ContinuousAt (jet i) t :=
  (jet_deriv i h).continuousAt

theorem average_deriv (μ : Trial Q) {f g : ℝ → Dist Q → ℝ}
    (hc : ∀ᶠ u in 𝓝 (0:ℝ), Continuous (f u))
    (hg : ∀ᶠ u in 𝓝 (0:ℝ), ∀ p : Dist Q, ContinuousAt (Function.uncurry g) (u,p))
    (hd : ∀ᶠ u in 𝓝 (0:ℝ), ∀ p, HasDerivAt (fun s => f s p) (g u p) u) :
    HasDerivAt (fun u => av μ (f u)) (av μ (g 0)) 0 := by
  obtain ⟨ε,hε,hu⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (hg.and hd)
  have he : ContinuousOn (Function.uncurry g)
      (Metric.closedBall (0:ℝ) ε ×ˢ (Set.univ : Set (Dist Q))) :=
    fun z hz => ((hu hz.1).1 _).continuousWithinAt
  obtain ⟨B,hB⟩ := ((isCompact_closedBall _ _).prod isCompact_univ).exists_bound_of_continuousOn he
  have h0 : Continuous (g 0) := continuous_iff_continuousAt.mpr fun p =>
    (hg.self_of_nhds p).comp (continuous_const.prodMk continuous_id).continuousAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=(μ : Measure (Dist Q))) (F:=f) (F':=g) (bound:=fun _ => B)
    (Metric.closedBall_mem_nhds _ hε)
    (hc.mono fun _ h => h.aestronglyMeasurable)
    (hc.self_of_nhds.integrable_of_hasCompactSupport (.of_compactSpace _))
    h0.aestronglyMeasurable (ae_of_all _ fun p u h => hB (u,p) ⟨h,Set.mem_univ _⟩)
    (integrable_const _) (ae_of_all _ fun p _ h => (hu h).2 p)).2

end
end Selection.Optimizers
