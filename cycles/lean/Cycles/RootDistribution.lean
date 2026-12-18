module
public import Cycles.IndexedScore

@[expose] public section
namespace Cycles.Balls
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical


variable {A : Type 1} {B : Balls A} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G : ℕ → RootSample A}
    {X : ℕ → Ω → A} {r : ℕ}

/-- The distribution of unlabelled rooted balls. Only events invariant
under a change of the vertex numbering need to be measurable. -/
def distribution (B : Balls A) (μ : Measure Ω) (X : ℕ → Ω → A) : B.Law :=
  fun l t => μ.real {ω | B.kind l (X l ω) = t}

def observable (B : Balls A) (X : ℕ → Ω → A) :=
  ∀ l t, MeasurableSet {ω | B.kind l (X l ω) = t}

theorem marginal (h : B.Converges G (B.distribution μ X))
    (hf : B.FiniteTypes G) (hm : B.observable X)
    (f : A → ℝ) (hi : B.Invariant r f) :
    Integrable (fun ω => f (X r ω)) μ ∧
      (∫ ω, f (X r ω) ∂μ) = B.eval (B.distribution μ X) r f := by
  let T := (hf r).toFinset
  let Z (t : B.Kind r) := {ω | B.kind r (X r ω) = t}
  let g (a : A → ℝ) (ω : Ω) := ∑ t ∈ T, (Z t).indicator (fun _ => a t.out) ω
  have int (a : A → ℝ) : Integrable (g a) μ :=
    integrable_finsetSum _ (fun t _ => (integrable_const _).indicator (hm r t))
  have eq (a : A → ℝ) : (∫ ω, g a ω ∂μ) = B.eval (B.distribution μ X) r a := by
    unfold g
    rw [integral_finsetSum _ (fun t _ => (integrable_const _).indicator (hm r t)),finite_eval h (hf r)]
    apply sum_congr rfl
    intro t _
    rw [integral_indicator_const _ (hm r t)]
    rfl
  have alt (a : A → ℝ) (ω : Ω) :
      g a ω = if B.kind r (X r ω) ∈ T then a (B.kind r (X r ω)).out else 0 := by
    simp [g,Z,Set.indicator]
  have mass : B.eval (B.distribution μ X) r (fun _ => 1) = 1 := by
    have ht := Balls.tendsto (r:=r) h hf (f:=fun _ => 1) (fun _ _ _ => rfl)
    simp only [RootSample.avg, Dist.const] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have sure : (fun ω => (1:ℝ) - g (fun _ => 1) ω) =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae _
      ((integrable_const (1:ℝ)).sub (int (fun _ => 1)))).mp
    · simp only [Pi.sub_apply]
      erw [integral_sub (integrable_const (1:ℝ)) (int (fun _ => 1)),eq (fun _ => 1),mass]
      simp
    · filter_upwards with ω
      change (0:ℝ) ≤ 1 - g (fun _ => 1) ω
      rw [alt (fun _ => 1) ω]
      split <;> simp
  have ae : g f =ᵐ[μ] fun ω => f (X r ω) := by
    filter_upwards [sure] with ω hω
    simp only [alt,Pi.zero_apply] at hω
    rw [alt]
    split
    · exact invariant_out hi _
    next hn => simp [hn] at hω
  exact ⟨(int f).congr ae, (integral_congr_ae ae.symm).trans (eq f)⟩

end
end Cycles.Balls
