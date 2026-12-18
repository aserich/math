module
public import Cycles.ScalarFormula
public import Cycles.PortFormula
public import Cycles.RoundLimit

@[expose] public section
namespace Cycles
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical


theorem optimum_limit {X : Type*} [Nonempty X] {C : ℝ} {v : ℕ → X → ℝ} {u : X → ℝ}
    (h : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ x, |v j x - u x| < ε)
    (hb : ∀ j x, v j x ≤ C) :
    Tendsto (fun j => ⨆ x, v j x) atTop (𝓝 (⨆ x, u x)) := by
  have fv (j : ℕ) : BddAbove (Set.range (v j)) := ⟨C,Set.forall_mem_range.mpr (hb j)⟩
  have fu : BddAbove (Set.range u) := by
    refine ⟨C,Set.forall_mem_range.mpr fun x =>
      le_of_tendsto (f:=fun j => v j x) (show Tendsto (fun j => v j x) atTop (𝓝 (u x)) from ?_) (Eventually.of_forall fun j => hb j x)⟩
    rw [Metric.tendsto_nhds]
    exact fun ε he => (h ε he).mono fun _ hj => by rw [Real.dist_eq]; exact hj x
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [h _ (half_pos he)] with j hj
  have hh : (⨆ x, v j x) ≤ (⨆ x, u x) + ε/2 :=
    ciSup_le fun x => by linarith only [(abs_lt.mp (hj x)).2,le_ciSup fu x]
  have hi : (⨆ x, u x) ≤ (⨆ x, v j x) + ε/2 :=
    ciSup_le fun x => by linarith only [(abs_lt.mp (hj x)).1,le_ciSup (fv j) x]
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem Graph.fixed_radius {G : ℕ → Graph} {μ : Graph.Law}
    (h : Graph.Sofic G μ) (q w : ℝ) (s : ℕ) :
    Tendsto (fun j => (G j).V_s q w s) atTop (𝓝 (⨆ p : EdgeRule s, Graph.Vμ μ q w p)) := by
  obtain ⟨d,hd⟩ := h.2
  exact optimum_limit (v := fun j p => (G j).ruleValue q w p)
    (fun _ he => (Graph.tracks h.1 hd q w s).uniform he)
    (fun j => Graph.rule_bound (G j) (hd j) q w)

theorem OrderRule.fixed_radius {Ω : Type*} [MeasurableSpace Ω] {L : Indexed.Law Ω}
    {G : ℕ → Graph} (h : L.approximates G) (q w : ℝ) (s : ℕ) :
    Tendsto (fun j => OrderRule.optimum (G j) q w s) atTop
      (𝓝 (⨆ p : OrderRule s, p.V q w L)) := by
  simp only [OrderRule.finite_supremum,OrderRule.limiting_supremum q w h]
  simpa only [(Indexed.Law.identification h q w _).2] using Graph.fixed_radius h q w s

namespace System

variable {b d : ℕ} {D : ℝ} {G : ℕ → System b} {μ : Law b}

theorem fixed_radius (h : ∀ j, (G j).Admissible d D) (ht : FiniteTables G) (hc : Locally G μ)
    (s : ℕ) :
    Tendsto (fun j => (G j).optimum s) atTop (𝓝 (⨆ p : Trial b s, Vμ μ p)) :=
  optimum_limit (v := fun j p => (G j).value p) (uniform_limit h ht hc s)
    (fun j p => (G j).trial_bound p (h j))

theorem PortTrial.fixed_radius (h : ∀ j, (G j).Admissible d D) (ht : FiniteTables G)
    (hc : Locally G μ) (s : ℕ) :
    Tendsto (fun j => PortTrial.optimum (G j) s) atTop (𝓝 (⨆ p : PortTrial b s, p.Vμ μ)) :=
  optimum_limit (X:=PortTrial b s) (v := fun j p => p.value (G j)) (PortTrial.uniform_limit h ht hc s)
    (fun j p => p.trial_bound (h j))

theorem PortTrial.continuous_formula (h : Marked G) (hd : ∀ j, (G j).Admissible d D) :
    ∃ S μ p, Discretization G d D S μ ∧ Tendsto (fun k => PortTrial.pressure (μ k)) atTop (𝓝 p) ∧
      Tendsto (fun j => (G j).P) atTop (𝓝 p) := by
  obtain ⟨S,ν,t,hν,ht,hg⟩ := System.continuous_formula h hd
  refine ⟨S,ν,t,hν,ht.congr' ?_,hg⟩
  exact Eventually.of_forall fun k => (PortTrial.same_limit
    (fun j => Admissible.round (hd j)) (hν.tables k) (hν.localLimit k)).symm

end System
end
end Cycles
