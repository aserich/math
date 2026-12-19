-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import SignedFormula

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Stationary

open Fusion Cavity Bulk
attribute [local instance] carrierMeasurable carrierBorel

/-!
A one-player formulation with a closed limiting stationarity condition.
A trial is a finite list of finite hierarchies with arbitrary real
probabilities. The partner distribution is prescribed by the trial.
There is no physical random graph in this formulation.
-/

variable {p L : ℕ} {d : ℝ≥0} {F : Table κ p} {ε : ℝ}

structure Trial (L : ℕ) where
  α : Type
  [finite : Fintype α]
  law : FiniteLaw α
  mark : α → Hierarchy L
  small : ∀ a, FiniteHierarchy L (mark a)

attribute [instance] Trial.finite

def Trial.outer (T : Trial L) : Hierarchy (L+1) := T.law.asProbability T.mark

def Trial.partners (T : Trial L) (p : ℕ) : Menu L p :=
  menu (tuples T.law p) (fun a => (0,⟨fun i => T.mark (a i),fun _ => T.small _⟩))

/-- The diagonal site-minus-edge expression in the uniform prior convention. -/
def mp (d : ℝ≥0) (F : Table κ p) (T : Trial L) :=
  siteVal d F (T.partners p) - p*(d:ℝ)*edge F T.outer

/-- Agreement of the star response with the incoming mark law on all
single-mark log tests. The quantifier is inside the error bound. -/
def Balanced (d : ℝ≥0) (F : Table κ p) (T : Trial L) (ε : ℝ) :=
  ∀ v, |first d F (T.partners p) v - field F T.outer v| ≤ ε

/-- Attainable stationary limit values, over diverging grids. -/
def values (d : ℝ≥0) (F : Table κ p) : Set ℝ :=
  {z | ∃ (l : ℕ → ℕ) (T : ∀ n, Trial (l n)), Tendsto l atTop atTop ∧
    Tendsto (fun n => mp d F (T n)) atTop (𝓝 z) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Balanced d F (T n) ε}

lemma edge_identity (T : Trial L) (F : Table κ p) :
    fieldVal F T.outer (T.partners p) = edge F T.outer := by
  obtain ⟨B,hb,hf⟩ := finite_bound F
  unfold fieldVal Trial.partners
  rw [menu_mean _ _ (field F T.outer),edge_eq F hf]
  have h := meanVal_facts L F hf
  let μ := fun _ : Fin (p+1) => T.outer.toMeasure
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := fun _ => T.outer.property
  have hh := @integral_slice _ _ _ _ _ _ _ h.1 _ h.2 μ hμ 0
  rw [hh]
  exact (FiniteLaw.integral_pi_asProbability (fun _ : Fin p => T.law) (fun _ => T.mark)
    (fun z => ∫ y, meanVal L F (join 0 y z) ∂T.outer.toMeasure)).symm

lemma lower_at (hd : 0 < d) (hr : Reversible F) (T : Trial L)
    (h : Balanced d F T ε) :
    upperValue d F L ≤ mp d F T + 2*(intensity p d:ℝ)*ε :=
  stationary_upper hr hd T.outer (T.partners p) h (edge_identity T F)

end Stationary

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
