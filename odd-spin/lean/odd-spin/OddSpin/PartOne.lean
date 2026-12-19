module
public import OddSpin.ActualGraph
public import StationaryFormula

@[expose] public section
open MeasureTheory Filter Topology ProbabilityTheory
open OAI.DilutedSpinGlass OAI.DilutedSpinGlass.UniversalDictionary.Flexible
open scoped NNReal
namespace OddSpin.Link
noncomputable section
open OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement


/-! # Finite witnesses and the limiting pressure

This imports the actual finite-game proof, recompiled with the
toolchain of the weak-interaction argument. The projection into
moment coordinates is a separate step. -/

open Physical Stationary
variable {p : ℕ} {d : ℝ≥0}

def value (p : ℕ) (d : ℝ≥0) (β : ℝ) :=
  gameValue d (signedTable p β) - d * Real.log (Real.cosh β)

theorem limit (p : ℕ) (hd : 0 < d) (β : ℝ) :
    Tendsto (normalized (p+1) d β) atTop (𝓝 (value p d β)) := by
  apply Physical.normalize (z:=gameValue d (signedTable p β))
  exact (counting_formula p hd β).congr
    (fun n => (actual_pressure p n d β).symm)

theorem witnesses (p : ℕ) (hd : 0 < d) (β : ℝ) :
    ∃ (l : ℕ → ℕ) (T : ∀ n, Trial (l n)), Tendsto l atTop atTop ∧
      Tendsto (fun n => mp d (signedTable p β) (T n) - d * Real.log (Real.cosh β))
        atTop (𝓝 (value p d β)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Balanced d (signedTable p β) (T n) ε := by
  obtain ⟨l,T,hl,ht,he⟩ := (stationary_formula hd (Bulk.signed_symmetric p β)
    (Fusion.signed_reversible p β)).1
  exact ⟨l,T,hl,ht.sub_const _,he⟩

theorem upper_limit (p : ℕ) (hd : 0 < d) (β : ℝ) :
    Tendsto (fun L => upperValue d (signedTable p β) L - d * Real.log (Real.cosh β))
      atTop (𝓝 (value p d β)) := (signed_formula p hd β).1.sub_const _


end
end OddSpin.Link
