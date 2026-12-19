-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import SwapBound

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Bulk

open Fusion Cavity
attribute [local instance] carrierMeasurable carrierBorel

/-! Each mark contributes a bounded local term on its own independent
finite alphabet. The index set of mark types is countably infinite. -/
variable {l L N : ℕ}

abbrev Place (L N : ℕ) := Kind L × Fin N
abbrev MarkType {L : ℕ} (a : Kind L) := Alphabet a.1
abbrev MarkRow (a : Fin l → Kind L) := (j : Fin l) → MarkType (a j)

def modulator (u : Kind L → ℝ) (i : Kind L) (s : Spin) (y : FinitePath (MarkType i) (L+1)) :=
  1 + extractionProbe i.2 * direction i.1 s y +
    boundParameter (probeLow i.2) (probeHigh i.2) (u i) * anchor i.1 s y

lemma log_le (u : Kind L → ℝ) (i : Kind L) (s : Spin) (y : FinitePath (MarkType i) (L+1)) :
    |Real.log (modulator u i s y)| ≤ 1 :=
  parameterFactor_log_bound (id : Kind L → Kind L)
    (fun i => probeLow i.2) (fun i => probeHigh i.2) (fun i => extractionProbe i.2)
    (fun i => (probeLow_lt_high i.2).le) (fun i => probe_interval_quarter i.2)
    (fun i => extractionProbe_abs_le_quarter i.2)
    (fun j (_ : FinitePath (MarkType i) (L+1)) z => direction j.1 s z)
    (fun i _ z => anchor i.1 s z) (fun _ _ _ => direction_bound _ _ _)
    (fun _ _ _ => anchor_bound _ _ _) u i y y

def row (u : Kind L → ℝ) (a : Fin l → Kind L) (t : Fin l → Fin N) : Decor L N where
  α := MarkRow a
  U := markPrior _ (fun d => FiniteLaw.pi (fun i => prior (a i).1 d))
  H y σ := ∑ i, Real.log (modulator u (a i) (σ (t i)) (pathMap (fun x => x i) _ y))

def located (u : Kind L → ℝ) (w : Fin l → Place L N) :=
  row u (fun i => (w i).1) (fun i => (w i).2)

lemma row_le (u : Kind L → ℝ) (a : Fin l → Kind L) (t : Fin l → Fin N) (y σ) :
    |(row u a t).H y σ| ≤ l := by
  dsimp only [row]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => log_le u (a i) _ _)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

lemma lift_row (u : Kind L → ℝ) (a : Fin l → Kind L) (t : Fin l → Fin N) :
    (row u a t).lift = row u a (fun i => (t i).succ) := rfl

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
