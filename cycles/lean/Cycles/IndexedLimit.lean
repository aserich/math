module
public import Cycles.RootDistribution

@[expose] public section
namespace Cycles.Indexed
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical


/-- A random rooted locally finite graph. Its numbering may be arbitrary.
Only the rooted ball events are used in computing the outer expectation. -/
structure Law (Ω : Type*) [MeasurableSpace Ω] where
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  graph : Ω → Indexed
  root : Ω → ℕ
  meas : Graph.balls.observable (fun r ω => (graph ω).view (root ω) r)

attribute [instance] Law.prob

namespace Law
variable {Ω : Type*} [MeasurableSpace Ω] (L : Law Ω)
    {G : ℕ → Graph} {q w : ℝ} {s : ℕ}

def balls (r : ℕ) (ω : Ω) := (L.graph ω).view (L.root ω) r
def distribution := Graph.balls.distribution L.μ L.balls

def V (q w : ℝ) (p : EdgeRule s) := ∫ ω, (L.graph ω).expected (L.root ω) q w p ∂L.μ

def approximates (G : ℕ → Graph) := Graph.Sofic G L.distribution

variable {L}

theorem identification (h : L.approximates G) (q w : ℝ) (p : EdgeRule s) :
    Integrable (fun ω => (L.graph ω).expected (L.root ω) q w p) L.μ ∧
    L.V q w p = Graph.Vμ L.distribution q w p := by
  obtain ⟨d,hd⟩ := h.2
  have hh (k : ℕ) := Balls.marginal h.1 (Graph.finite_types hd) L.meas
    _ (Graph.invariant q w p k)
  have he := cutoff_integral (fun k => (hh k).1) (g:=fun ω =>
    (L.graph ω).expected (L.root ω) q w p) (C:=|log q|)
    (fun k hk ω => (L.graph ω).expected_error (L.root ω) q w p k hk)
  refine ⟨he.1,tendsto_nhds_unique he.2.2 ?_⟩
  exact (Graph.truncation_limit h q w p).congr' (Eventually.of_forall fun k => (hh k).2.symm)

theorem rule_limit (h : L.approximates G) (q w : ℝ) (p : EdgeRule s) :
    Tendsto (fun j => (G j).ruleValue q w p) atTop (𝓝 (L.V q w p)) := by
  rw [(identification h q w p).2]
  exact Graph.rule_limit h q w p

/-- The probability-law version of Theorem 2. The supremum is taken over
all radii and order rules. V integrates the literal score at the root,
with fresh independent edge labels and the whole open component. -/
theorem formula (h : L.approximates G) (hq : 1 < q) (hw : 0 < w) :
    Tendsto (fun j => (G j).P q w) atTop (𝓝 (⨆ s, ⨆ p : EdgeRule s, L.V q w p)) := by
  obtain ⟨d,hd⟩ := h.2
  simpa only [(identification h q w _).2] using Graph.formula h.1 hd hq hw

theorem independent {H : ℕ → Graph} (h : L.approximates G) (h' : L.approximates H)
    (hq : 1 < q) (hw : 0 < w) :
    Tendsto (fun j => (G j).P q w) atTop (𝓝 (⨆ s, ⨆ p : EdgeRule s, L.V q w p)) ∧
    Tendsto (fun j => (H j).P q w) atTop (𝓝 (⨆ s, ⨆ p : EdgeRule s, L.V q w p)) :=
  ⟨formula h hq hw,formula h' hq hw⟩

end Law
end
end Cycles.Indexed
