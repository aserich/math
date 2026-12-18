module
public import Selection.Nonnegative

@[expose] public section
namespace Selection.Statement
open Real MeasureTheory Filter Topology
noncomputable section

set_option linter.deprecated false in
abbrev Prob (X : Type) [Fintype X] := ↥(stdSimplex ℝ X)
abbrev Law (X : Type) [Fintype X] := ProbabilityMeasure (Prob X)
abbrev Intensity (X : Type) := ((X → ℝ) → ℝ) → ℝ

/-- Integrate a list of independent draws against E, with no normalization. -/
def draws {X : Type} (E : (X → ℝ) → ℝ) : (m : ℕ) → ((Fin m → X) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | m+1, f => E fun x => draws E m (fun w => f (Fin.cons x w))

variable {X Q : Type} [Fintype X] [Fintype Q] {k : ℕ}

/-- Poisson reference expectation. Each event v contributes likelihood v(x).
    The exponential inside the series accounts for absent events. -/
def poisson (p : X → ℝ) (L : Intensity X) (F : (X → ℝ) → ℝ) :=
  exp (-L (fun _ => 1)) * ∑' m : ℕ, (draws L m fun w => F fun x =>
    p x * exp (L fun v => 1 - v x) * ∏ j, w j x) / (m.factorial : ℝ)

def info (u : X → ℝ) := (∑ x, u x) * log (∑ x, u x)

/-- A posterior test weighted by total likelihood. At zero its value is zero. -/
def test (p : Prob Q) (f : Prob Q → ℝ) (w : Q → ℝ) : ℝ := by
  classical
  let u := fun c => max (w c) 0
  let r : Prob Q := if h : 0 < ∑ c, u c ∧ ∀ c, 0 ≤ u c then
    ⟨fun c => u c / ∑ i, u i, fun c => div_nonneg (h.2 c) h.1.le,
     by rw [← Finset.sum_div]; exact div_self h.1.ne'⟩ else p
  exact (∑ c, u c) * f r

def mean (μ : Law Q) (f : Prob Q → ℝ) := ∫ x, f x ∂(μ : Measure (Prob Q))
def extend (W : (Fin k → Q) → ℝ) (u : Fin k → Prob Q) :=
  ∑ z : Fin k → Q, (∏ j, u j (z j)) * W z
def dirac (c : Q) : Prob Q := by
  classical
  exact ⟨fun i => if c = i then 1 else 0, by intro i; by_cases h : c = i <;> simp [h], by simp⟩

def inbox (W : (Fin k → Q) → ℝ) (t : ℝ) (μ : Law Q) : Intensity Q :=
  fun f => t * ∑ j : Fin k, draws (mean μ) k fun u =>
    f fun c => extend W (Function.update u j (dirac c))

def fixed (p : Prob Q) (W : (Fin k → Q) → ℝ) (t : ℝ) (μ : Law Q) :=
  (∀ c, mean μ (fun x => x c) = p c) ∧ ∀ f : Prob Q → ℝ, Continuous f →
    mean μ f = poisson p (inbox W t μ) (test p f)

def J (p : Prob Q) (W : (Fin k → Q) → ℝ) (t : ℝ) (μ : Law Q) :=
  poisson p (inbox W t μ) info - ((k:ℝ)-1)*t *
    draws (mean μ) k (fun u => let x := extend W u; x * log x - x + 1)

/-- Independent labels and all ordered k-tuples, with replacement. -/
def graph (p : Prob Q) (W : (Fin k → Q) → ℝ) (t : ℝ) (n : ℕ) :=
  poisson (fun z : Fin n → Q => ∏ i, p (z i))
    (fun f => ((Fintype.card (Fin n):ℝ)*t / (Fintype.card (Fin n):ℝ)^k) *
      ∑ i : Fin k → Fin n, f fun z => W (z ∘ i)) info / n

/-- Exact selection, including vanishing prior entries and hard constraints. -/
theorem selection (p : Prob Q) (W : (Fin k → Q) → ℝ) (t : ℝ)
    (hW : ∀ z, 0 ≤ W z) (ht : 0 ≤ t) :
    ∃ μ : Law Q, fixed p W t μ ∧
      (∀ ν : Law Q, fixed p W t ν → J p W t ν ≤ J p W t μ) ∧
      Tendsto (graph p W t) atTop (𝓝 (J p W t μ)) := by
  have e {X : Type} (E : (X → ℝ) → ℝ) (m : ℕ) (f : (Fin m → X) → ℝ) :
      draws E m f = Selection.batch E m f := by
    induction m with
    | zero => rfl
    | succ m ih => rw [draws, Selection.batch]; simp only [ih]
  unfold fixed J graph poisson inbox
  simp only [e]
  exact Selection.nonnegative_limit p hW ht

end
end Selection.Statement
