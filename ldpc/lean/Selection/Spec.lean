module
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

set_option linter.deprecated false in
/-- The ordinary compact real probability simplex on a finite set. -/
abbrev Dist (Q : Type) [Fintype Q] := ↥(stdSimplex ℝ Q)
abbrev Trial (Q : Type) [Fintype Q] := ProbabilityMeasure (Dist Q)
abbrev Rate (S : Type) := ((S → ℝ) → ℝ) → ℝ

def batch {X : Type} (E : (X → ℝ) → ℝ) :
    (d : ℕ) → ((Fin d → X) → ℝ) → ℝ
  | 0, f => f (Fin.elim0)
  | d+1, f => E fun x => batch E d (fun xs => f (Fin.cons x xs))

variable {S Q : Type} [Fintype S] [Fintype Q] {k : ℕ}

def total (u : S → ℝ) := ∑ c, u c
def score (u : S → ℝ) := total u * log (total u)
def phi (y : ℝ) := y * log y - y + 1

def posterior (p : Dist S) (u : S → ℝ) : Dist S := by
  classical
  exact if h : 0 < total u ∧ ∀ c, 0 ≤ u c then
    ⟨fun c => u c / total u, fun c => div_nonneg (h.2 c) h.1.le,
     by rw [← Finset.sum_div]; exact div_self h.1.ne'⟩ else p

/-- Extend to signed vectors continuously by projecting onto the orthant.
    All likelihoods used by the theorem are already nonnegative. -/
def cone (u : S → ℝ) := fun c => max (u c) 0

def weighted (p : Dist S) (f : Dist S → ℝ) (u : S → ℝ) :=
  total (cone u) * f (posterior p (cone u))

/-- Reference intensity L of likelihood vectors. Expand in the number of
    events. The initial vector contains the no-event likelihood. -/
def cloud (p : Dist S) (L : Rate S) (f : (S → ℝ) → ℝ) :=
  exp (-L (fun _ => 1)) * ∑' r : ℕ,
    (batch L r fun v => f fun c =>
      p c * exp (L fun w => 1 - w c) * ∏ j, v j c) / (r.factorial : ℝ)

def av (μ : Trial Q) (f : Dist Q → ℝ) := ∫ x, f x ∂(μ : Measure (Dist Q))

def multi (W : (Fin k → Q) → ℝ) (u : Fin k → Dist Q) :=
  ∑ z : Fin k → Q, (∏ j, u j (z j)) * W z

def atom (c : Q) : Dist Q := by
  classical
  exact ⟨fun i => if c = i then 1 else 0, by intro i; by_cases h : c = i <;> simp [h], by simp⟩

def slice (W : (Fin k → Q) → ℝ) (u : Fin k → Dist Q) (j : Fin k) (c : Q) :=
  multi W (Function.update u j (atom c))

def energy (W : (Fin k → Q) → ℝ) (μ : Trial Q) :=
  batch (av μ) k (fun u => phi (multi W u))

def messages (t : ℝ) (W : (Fin k → Q) → ℝ) (μ : Trial Q) : Rate Q :=
  fun f => t * ∑ j, batch (av μ) k (fun u => f (slice W u j))

def Fixed (p : Dist Q) (W : (Fin k → Q) → ℝ) (t : ℝ) (μ : Trial Q) : Prop :=
  (∀ c, av μ (fun u => u c) = p c) ∧
  ∀ f : Dist Q → ℝ, Continuous f →
    av μ f = cloud p (messages t W μ) (weighted p f)

def bethe (p : Dist Q) (W : (Fin k → Q) → ℝ) (t : ℝ) (μ : Trial Q) :=
  cloud p (messages t W μ) score - ((k : ℝ) - 1) * t * energy W μ

def independent {V : Type} [Fintype V] [DecidableEq V] (p : Dist Q) :
    Dist (V → Q) := by
  classical
  refine ⟨fun z => ∏ i, p (z i), fun z => Finset.prod_nonneg
    (fun i _ => p.2.1 _), ?_⟩
  rw [← Fintype.prod_sum]
  simp

/-- Each ordered k-tuple has reference rate n t / n^k. -/
def graphRate {V : Type} [Fintype V] (W : (Fin k → Q) → ℝ) (t : ℝ) :
    Rate (V → Q) := fun f =>
  ((Fintype.card V : ℝ) * t / (Fintype.card V : ℝ) ^ k) *
    ∑ i : Fin k → V, f (fun z => W (z ∘ i))

def density (p : Dist Q) (W : (Fin k → Q) → ℝ) (t : ℝ) (n : ℕ) :=
  cloud (independent (V := Fin n) p) (graphRate W t) score / (n : ℝ)

/-- A maximizing fixed law exists and the sequence of actual normalized
    graph divergences converges to its objective. -/
def SelectionLimit (p : Dist Q) (W : (Fin k → Q) → ℝ) (t : ℝ) : Prop :=
  ∃ μ : Trial Q, Fixed p W t μ ∧
    (∀ ν : Trial Q, Fixed p W t ν → bethe p W t ν ≤ bethe p W t μ) ∧
    Tendsto (density p W t) atTop (𝓝 (bethe p W t μ))

end
end Selection

