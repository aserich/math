module
public import Bethe.GWProduct

@[expose] public section
namespace Bethe.GW
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

/-- A probability distribution on nonnegative messages, viewed as a
measure on the real line with the indicated support. -/
structure Law where
  μ : Measure ℝ
  [prob : IsProbabilityMeasure μ]
  nonneg : ∀ᵐ u ∂μ, 0 ≤ u

attribute [instance] Law.prob

abbrev Input (W : ℝ) := Mark W × ℝ
abbrev Inputs (W : ℝ) := ℕ → Input W

variable {W c : ℝ}

def update (c : ℝ) (t : Tip W) (z : Inputs W) : ℝ :=
  t.2.val + ∑ j ∈ range ((root t).1-1), g c (z j).1 (z j).2

def ℓ (c u : ℝ) := exp u / (exp u + c)
def k (c u : ℝ) := 1 / (exp u + c)

def siteLog (c : ℝ) (v : Site W) (z : Inputs W) : ℝ :=
  log (exp v.2.val * ∏ j ∈ range v.1, (1+(z j).1.val*ℓ c (z j).2)
    + c * ∏ j ∈ range v.1, (1+(z j).1.val*k c (z j).2))

def pairLog (c w u v : ℝ) : ℝ := log (1+w*(ℓ c u*ℓ c v + c*k c u*k c v))

theorem input_m (c : ℝ) (j : ℕ) :
    Measurable (fun z : Inputs W => g c (z j).1 (z j).2) := by
  unfold g
  fun_prop

theorem update_m (c : ℝ) :
    Measurable (fun z : Tip W × Inputs W => update c z.1 z.2) :=
  (measurable_subtype_coe.comp measurable_fst.snd).add
    (meas_sum (meas_discrete (fun i => range (i-1)) (mroot.comp measurable_fst).fst)
      (fun i => (input_m c i).comp measurable_snd))

theorem siteLog_m (c : ℝ) :
    Measurable (fun z : Site W × Inputs W => siteLog c z.1 z.2) := by
  refine meas_select (f:=fun (z : Site W × Inputs W) (d : ℕ) => siteLog c (d,z.1.2) z.2)
    (fun d => ?_) measurable_fst.fst
  unfold siteLog k ℓ
  dsimp only
  fun_prop

theorem pairLog_m (c : ℝ) :
    Measurable (fun z : ℝ × Mark W × ℝ => pairLog c z.2.1 z.1 z.2.2) := by
  unfold pairLog k ℓ
  fun_prop

namespace Data
variable (D : Data W)

abbrev inputs (ξ : Law) : Measure (Inputs W) := copies ℕ (D.weights.prod ξ.μ)
abbrev senders (ξ : Law) : Measure (Tip W × Inputs W) := D.palm.prod (D.inputs ξ)
abbrev receivers (ξ : Law) : Measure (Site W × Inputs W) := D.sites.prod (D.inputs ξ)
abbrev pairLaw (ξ : Law) : Measure (ℝ × Mark W × ℝ) := ξ.μ.prod (D.weights.prod ξ.μ)

/-- Law of the degree-biased recursion, with one slot left out. -/
def R (c : ℝ) (ξ : Law) : Measure ℝ :=
  (D.senders ξ).map (fun x => update c x.1 x.2)

/-- The site log normalizer minus half the mean degree times the
two-input edge log normalizer, with original edge weights. -/
def J (c : ℝ) (ξ : Law) :=
  (∫ z, siteLog c z.1 z.2 ∂D.receivers ξ) -
    D.mean/2 * ∫ z, pairLog c z.2.1 z.1 z.2.2 ∂D.pairLaw ξ

def levels (c : ℝ) : Set ℝ := {r | ∃ ξ : Law, D.R c ξ = ξ.μ ∧ D.J c ξ = r}

def correction := D.mean/2 * ∫ w, log (1+w.val) ∂D.weights

end Data
end
end Bethe.GW
