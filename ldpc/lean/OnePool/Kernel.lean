module
public import OnePool.Code

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]
  {P : Profile Bool Unit d m k}
  {q : Fin m → Selection.Dist T} {z : Fin m → T → ℝ}

/-- Conditional entropy of a word uniform in the code at this matching.
    The local channels, with their types, remain part of the observation. -/
def givenWiring (P : Profile Bool Unit d m k) (e : Design n P.tag) :=
  remaining (lottery (code_nonempty P e)) (stack (observed P.model))

def codeEntropy (P : Profile Bool Unit d m k) (n : ℕ) :=
  (wireLaw n P.tag).E (givenWiring P) / n / d

theorem transport (h : Binary P b) (e : Design n P.tag) :
    let p := iid P.model.prior n
    network P.model (full Bool k n) e (fun v =>
      weighted p entropy ((p : Words n d → ℝ)*v)) = givenWiring P e := by
  let l := h.good.ready
  have hc := stack_block l.ge fun i : Fin n => l.loc.map (fun x : Words n d => x i)
  have ht := stack_block l.ge fun i : Fin n => l.fac.map (readRow P.model e i)
  exact coset translate _ (flat_prior h) (code_nonempty P e) (code_iff P e) hc
    (word_invariant h) ht (code_fibre h e)

theorem code_eq (h : Binary P b) : P.posteriorEntropy = codeEntropy P := by
  funext n
  exact congrArg (fun x : ℝ => x / n / d) ((wireLaw n P.tag).eq (transport h))

theorem code_formula [NeZero d] [NeZero k] (h : Binary P b) :
    ∃ x : Belief, SymmetricLaw x ∧ P.step 1 (common k x) = common k x ∧
      (∀ y : Belief, functional P y ≤ functional P x) ∧
      Tendsto (codeEntropy P) atTop (𝓝 (functional P x)) := by
  rw [← code_eq h]
  exact symmetric_selection h


end
end OnePool
