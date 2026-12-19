-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import TestCriterion

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Cavity

open Fusion Counts
attribute [local instance] carrierMeasurable carrierBorel

/-- The lower-bound criterion. The physical inputs left to check are the
increment estimate and exchangeability after testing. No a priori limiting
order parameter or compactness theorem is needed for this version. -/
theorem cavity_criterion {p : ℕ} {F : Table κ p} {d : ℝ≥0}
    (hr : Reversible F) (hd : 0 < d) (j : Fin (p+1))
    {M : Family} {Ns : ℕ → ℕ → ℕ} {us : (L : ℕ) → ℕ → Kind L → ℝ}
    (hc : NearSequence M Ns us) (hN : ∀ L, Tendsto (Ns L) atTop atTop)
    (X : (l n : ℕ) → Experiment l (Ns l n+1))
    (h : ∀ L n, (X L n).scatter = physicalShapeDeviation M (Ns L n+1) L (us L n))
    (hx : ∀ L ε, 0 < ε → ∀ᶠ n in atTop, Exchange d F j (X L n) ε)
    {A : ℝ} (hi : ∀ L ε, 0 < ε → ∀ᶠ n in atTop,
      addSpin d F j (X L n) - addEdges d F (X L n) ≤ A+ε) :
    ∀ ε, 0 < ε → ∀ᶠ L in atTop, upperValue d F L ≤ A+ε := by
  intro ε he
  obtain ⟨B,hb,hf⟩ := finite_bound F
  let D := 5+10*(intensity p d:ℝ)
  have hD : 0 < D := by unfold D; positivity
  let δ := ε/D
  have hp : 0 < δ := div_pos he hD
  have hh : (5+10*(intensity p d:ℝ))*δ = ε := mul_div_cancel₀ _ hD.ne'
  obtain ⟨K,hK,hu⟩ := (((excess_limit (intensity p d) hb).eventually (gt_mem_nhds hp)).and
    ((excess_limit (excessRate p d) hb).eventually (gt_mem_nhds hp))).exists
  have ha := physical_approximation hc hN X h (K*(p+1)+1)
    (show 0 ≤ B+B*K by positivity) hp
  filter_upwards [ha] with L hL
  obtain ⟨n,⟨⟨R,hR⟩,hex⟩,hinc⟩ := ((hL.and (hx L δ hp)).and (hi L δ hp)).exists
  have hs := test_criterion hr hd j hR hb hf hp.le hK.le hu.le hex
  linarith

#print axioms cavity_criterion

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
