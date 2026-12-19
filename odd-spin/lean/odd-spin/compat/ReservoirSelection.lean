-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import BestShift

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Bulk

open Fusion Cavity
attribute [local instance] carrierMeasurable carrierBorel

variable {p : ℕ} {F : Table κ p} {d : ℝ≥0}

def energyFloor (d : ℝ≥0) (F : Table κ p) := liminf (specific d F) atTop

lemma low_sizes (d : ℝ≥0) (F : Table κ p) {A : ℝ} (hA : energyFloor d F < A) :
    ∃ Ns : ℕ → ℕ → ℕ, (∀ L, Tendsto (Ns L) atTop atTop) ∧
      ∀ L n, potential d F L (Ns L n+1+1) - potential d F L (Ns L n+1) ≤ A := by
  obtain ⟨hl,hu⟩ := specific_bounds d F
  have hh (L n : ℕ) := arbitrarily_large_low_increment (fun k => potential d F L (k+1))
    (specific d F) hl hu.isCoboundedUnder_ge (potential_approx d F L) hA n
  choose Ns hg using hh
  exact ⟨Ns,fun L => tendsto_atTop_mono (fun n => (hg L n).1) tendsto_id,fun L n => (hg L n).2⟩

lemma exchange_sizes {B : ℝ} (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B)
    (hs : Symmetric F) (d : ℝ≥0) (j : Fin (p+1))
    {Ns : ℕ → ℕ → ℕ} (ht : ∀ L, Tendsto (Ns L) atTop atTop)
    (L : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, Exchange d F j (context d F (Ns L n+1) (controls d F Ns L n)) ε := by
  have hh := (exchange_limit B d p).comp ((tendsto_add_atTop_nat 1).comp (ht L))
  filter_upwards [hh.eventually (gt_mem_nhds he)] with n hn
  intro v
  exact (exchange hb hf hs (controls d F Ns L n) d j v).trans hn.le

lemma increment_sizes {B : ℝ} (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B)
    (hs : Symmetric F) (d : ℝ≥0) (j : Fin (p+1))
    {Ns : ℕ → ℕ → ℕ} (ht : ∀ L, Tendsto (Ns L) atTop atTop)
    {A : ℝ} (hi : ∀ L n, potential d F L (Ns L n+1+1) - potential d F L (Ns L n+1) ≤ A)
    (L : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop,
      addSpin d F j (context d F (Ns L n+1) (controls d F Ns L n)) -
        addEdges d F (context d F (Ns L n+1) (controls d F Ns L n)) ≤ A+ε := by
  have hh := ((joint_limit B d p).add scoreScale_succ_difference_tendsto).comp
    ((tendsto_add_atTop_nat 1).comp (ht L))
  rw [add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds he)] with n hn
  have hx := (abs_le.mp (increment (N := Ns L n+1) hb hf hs (controls d F Ns L n) d j)).1
  have hp := step_upper d F L (Ns L n+1)
  dsimp only [controls,Function.comp_def] at hx hp hn ⊢
  linarith [hi L n]

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
