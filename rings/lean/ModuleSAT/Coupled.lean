module
public import ModuleSAT.Gate
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}

open MeasureTheory

/-- Arbitrary dependence across sizes is allowed. Only the marginal law at
    each size is used in the Borel–Cantelli argument. -/
theorem experiment_ae (w : Marks G F k) (h : Density M t)
    {Ω : Type*} [MeasurableSpace Ω] (p : Measure Ω)
    (Z : ∀ n : ℕ, Ω → Batch G F k (n+1) (M n))
    (hz : ∀ n E, p {x | E (Z n x)} = ENNReal.ofReal (chance (experiment w (n+1) (M n)) E)) :
    ∀ᵐ x ∂p, Tendsto (fun n => normalized (Z n x)) atTop (𝓝 (best w t 0)) := by
  let Bad (j n : ℕ) := {x | Deviates (best w t 0) (qn j) (Z n x)}
  have hh (j : ℕ) : ∀ᵐ x ∂p, ∀ᶠ n in atTop, x ∉ Bad j n := by
    apply ae_eventually_notMem
    have he (n : ℕ) : p (Bad j n) = ENNReal.ofReal
        (chance (experiment w (n+1) (M n)) (Deviates (best w t 0) (qn j))) := hz _ _
    simp only [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => chance_nn _ _)
      (experiment_summable w h (qn_pos j))]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_all_iff.mpr hh] with x hx
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt he
  filter_upwards [hx j] with n hn
  rw [Real.dist_eq]
  exact (lt_of_not_ge hn).trans hj

theorem experiment_mean (w : Marks G F k) (h : Density M t) :
    Tendsto (fun n => (experiment w (n+1) (M n)).E normalized) atTop (𝓝 (best w t 0)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (experiment_l1 w h)
  rw [Real.norm_eq_abs]
  have hh := (experiment w (n+1) (M n)).abs_le
    (fun Z => normalized Z - best w t 0)
  rwa [Dist.sub,Dist.const] at hh

end
end ModuleSAT

