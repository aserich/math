module
public import Bethe.ConvergenceTests
public import Bethe.OriginalBounds

@[expose] public section
namespace Bethe.Sampled
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]

variable {G : ∀ n, Ω n → Graph} {M : ∀ n ω, Model (G n ω)} {T : Tree} {c W : ℝ}

/-- The probability spaces and the finite underlying graphs may both
depend on n. The limiting tree law is deterministic. -/
def WeakInProb (μ : ∀ n, Measure (Ω n)) {G : ∀ n, Ω n → Graph}
    (M : ∀ n ω, Model (G n ω)) (T : Tree) :=
  ∀ r C (F : ∀ S : Tree, S.V → ℝ), BallTest r C F →
    InProb μ (fun n ω => (M n ω).ballTest r F) (∫ v, F T v ∂T.μ)

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem WeakInProb.pass (h : WeakInProb μ M T) (W : ℝ) (i : Index) :
    InProb μ (fun n ω => (M n ω).ballTest (depth i) (probe T W i)) (target T W i) :=
  h _ _ _ (probe_test T W i)

theorem WeakInProb.limits (h : WeakInProb μ M T) (hc : ∀ n ω, (M n ω).c = c)
    (hb : ∀ n ω, (M n ω).Marks W) (hW : T.Bounded W) :
    InProb μ (fun n ω => (M n ω).pressure) (T.bethe c) ∧
    InProb μ (fun n ω => (M n ω).bethe) (T.bethe c) := by
  constructor
  · apply diagonal (h.pass W)
    intro g _ x he
    have hh : Passes (G:=fun k => G (g k) (x k)) (fun k => M (g k) (x k)) T W := he
    exact (hh.sequence (fun _ => hc _ _) (fun _ => hb _ _) hW).limits.1
  apply diagonal (h.pass W)
  intro g _ x he
  have hh : Passes (G:=fun k => G (g k) (x k)) (fun k => M (g k) (x k)) T W := he
  exact (hh.sequence (fun _ => hc _ _) (fun _ => hb _ _) hW).limits.2

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem abs_limit {D : Graph} (N : Model D) (hc : N.c = c) (hb : N.Marks W) :
    |N.pressure| ≤ W + log (1+c) ∧ |N.bethe| ≤ W + log (1+c) := by
  have ha : 0 ≤ N.bethe := (div_nonneg (sum_nonneg fun i _ => N.hb i)
    D.n_pos.le).trans (Graph.B_floor N.hc N.hb N.hw)
  have he : N.pressure ≤ W + log (1+N.c) :=
    (Graph.P_independent N.hc N.hb N.hw).trans (N.uncoupled_range hb).2
  rw [← hc,abs_of_nonneg (ha.trans N.lower_bound),abs_of_nonneg ha]
  exact ⟨he,N.lower_bound.trans he⟩

theorem WeakInProb.mean_limits (h : WeakInProb μ M T) (hc : ∀ n ω, (M n ω).c = c)
    (hb : ∀ n ω, (M n ω).Marks W) (hW : T.Bounded W)
    (hp : ∀ n, Measurable (fun ω => (M n ω).pressure))
    (hm : ∀ n, Measurable (fun ω => (M n ω).bethe)) :
    InL1 μ (fun n ω => (M n ω).pressure) (T.bethe c) ∧
    InL1 μ (fun n ω => (M n ω).bethe) (T.bethe c) :=
  ⟨(h.limits hc hb hW).1.bounded hp fun n ω => (abs_limit _ (hc n ω) (hb n ω)).1,
    (h.limits hc hb hW).2.bounded hm fun n ω => (abs_limit _ (hc n ω) (hb n ω)).2⟩

end
end Bethe.Sampled
