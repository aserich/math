-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ApproxAll

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Cavity

open Fusion Counts
attribute [local instance] carrierMeasurable carrierBorel

abbrev order : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

lemma scatter_limit {N : ℕ → ℕ → ℕ} (X : (l n : ℕ) → Experiment l (N l n))
    (k : ℕ) (h : Tendsto (fun L => limsup (fun n => polar L (X L n).scatter k) atTop)
      atTop (𝓝 0)) :
    Tendsto (fun x : ℕ × ℕ => polar x.1 (X x.1 x.2).scatter k) order (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    exact Eventually.of_forall fun x => ha.trans_le (polar_nonneg
      (fun S => shapeDeviation_nonneg _ _ _ _ _) k)
  · intro b hb
    change ∀ᶠ L in atTop, ∀ᶠ n in atTop, polar L (X L n).scatter k < b
    filter_upwards [h.eventually (gt_mem_nhds hb)] with L hL
    refine eventually_lt_of_limsup_lt hL ?_
    refine isBoundedUnder_of_eventually_le (a := (2:ℝ)^(k+1)*2) (Eventually.of_forall fun n => ?_)
    apply qExpect_shape_bound _ (grid_strictMono (by omega)).monotone grid_nonneg
      (by simp [grid]) (grid_last (by omega))
    exact fun S => shapeDeviation_bound _ _ S _ _ (fun z w i => (abs_spin _).le)

/-- The same finite population works for all external hierarchies. -/
theorem approximate {N : ℕ → ℕ → ℕ} (X : (l n : ℕ) → Experiment l (N l n))
    (h : ∀ k, Tendsto (fun L => limsup (fun n => polar L (X L n).scatter k) atTop) atTop (𝓝 0))
    (a : ℕ) {B ε : ℝ} (hb : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ L in atTop, ∀ᶠ n in atTop, ∃ R, AccurateFor (X L n) R a B ε := by
  obtain ⟨K,hK⟩ := ((logSeries_tail_tendsto B).eventually (gt_mem_nhds he)).exists
  have hh : Tendsto (fun x : ℕ × ℕ => controlError x.1 a B K (X x.1 x.2).scatter)
      order (𝓝 (2*powerTail B K)) := by
    have hu := tendsto_finsetSum (Finset.range K) (fun k _ =>
      ((scatter_limit X k (h k)).const_mul (a:ℝ)).const_mul (|insertionRadius B|^(k+1)/(k+1)))
    simp only [mul_zero,Finset.sum_const_zero] at hu
    simpa only [controlError,add_zero] using hu.const_add (2*powerTail B K)
  have hg := hh.eventually (gt_mem_nhds (show 2*powerTail B K < ε from hK))
  change ∀ᶠ x in order, ∃ R, AccurateFor (X x.1 x.2) R a B ε
  filter_upwards [hg] with x hx
  exact fit_from_scatter _ _ _ hb hx

theorem physical_approximation {M : Family} {Ns : ℕ → ℕ → ℕ}
    {us : (L : ℕ) → ℕ → Kind L → ℝ} (hc : NearSequence M Ns us)
    (hN : ∀ L, Tendsto (Ns L) atTop atTop)
    (X : (l n : ℕ) → Experiment l (Ns l n+1))
    (h : ∀ L n, (X L n).scatter = physicalShapeDeviation M (Ns L n+1) L (us L n))
    (a : ℕ) {B ε : ℝ} (hb : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ L in atTop, ∀ᶠ n in atTop, ∃ R, AccurateFor (X L n) R a B ε := by
  refine approximate X ?_ a hb he
  intro k
  simp_rw [h]
  exact prescribed_trees M Ns us (hc.limit hN) k

#print axioms physical_approximation

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
