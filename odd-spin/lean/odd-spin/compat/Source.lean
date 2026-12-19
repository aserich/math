-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Stationary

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

variable {p L : ℕ} {α : Type} [Fintype α]

lemma finite_measure (P : FiniteLaw α) (f : α → Hierarchy L)
    (h : ∀ a, FiniteHierarchy L (f a)) : FiniteHierarchy (L+1) (P.asProbability f) := by
  let e := Fintype.equivFin α
  exact ⟨_,_,_,fun j => h (e.symm j),(atomicProbability_reindex e f P.nnWeights).symm⟩

lemma finite_code (L : ℕ) (T : KernelTower α (L+1)) (V : FinitePath α (L+1) → ℝ) :
    FiniteHierarchy L (encode L T V) := by
  induction L with
  | zero => trivial
  | succ L ih => exact finite_measure _ _ (fun a => ih (T.2 a) (fun y => V (a,y)))

/-- A spin with a finite tower of conditional laws. -/
structure Source (L : ℕ) where
  α : Type
  [finite : Fintype α]
  T : KernelTower α (L+1)
  V : FinitePath α (L+1) → Spin
  inside : TerminalInterior L T (fun y => spin (V y))

attribute [instance] Source.finite

def code (S : Source L) := encode L S.T (fun y => spin (S.V y))

def test (j : Fin (p+1)) (s : Fin p → Source L) : control L p :=
  (j, ⟨fun i => code (s i),fun _ => finite_code _ _ _⟩)

def mixing (P : FiniteLaw α) (f : α → Source L) : Hierarchy (L+1) :=
  P.asProbability (fun i => code (f i))

def menu {A : Type} [Fintype A] (P : FiniteLaw A) (f : A → control L p) : Menu L p :=
  let e := Fintype.equivFin A
  ⟨_,FiniteLaw.transport e P,f ∘ e.symm⟩

lemma menu_mean (P : FiniteLaw α) (f : α → control L p) (g : control L p → ℝ) :
    (menu P f).law.expect (fun a => g ((menu P f).v a)) = P.expect (fun i => g (f i)) := by
  dsimp only [menu]
  erw [FiniteLaw.expect_transport]; simp [Function.comp_def]

def tuples (P : FiniteLaw α) (p : ℕ) := FiniteLaw.pi (fun _ : Fin p => P)

def refs (j : Fin (p+1)) (f : α → Source L) (a : Fin p → α) := test j (f ∘ a)

def reference (P : FiniteLaw α) (j : Fin (p+1)) (f : α → Source L) : Menu L p :=
  menu (tuples P p) (refs j f)

lemma field_mix (P : FiniteLaw α) (f : α → Source L) (F : Table κ p) (v : control L p) :
    field F (mixing P f) v =
    P.expect (fun i => meanVal L F (join v.1 (code (f i)) v.2.val)) := by
  unfold field unary Replacement.site mixing
  rw [FiniteLaw.integral_asProbability]
  rfl

theorem reference_edge (P : FiniteLaw α) (f : α → Source L) (F : Table κ p) (j : Fin (p+1)) :
    fieldVal F (mixing P f) (reference P j f) = edge F (mixing P f) := by
  obtain ⟨B,hb,hf⟩ := finite_bound F
  unfold fieldVal reference
  rw [menu_mean _ _ (field F (mixing P f)),edge_eq F hf]
  have h := meanVal_facts L F hf
  let μ := fun _ : Fin (p+1) => (mixing P f).toMeasure
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := fun _ => (mixing P f).property
  have hh := @integral_slice _ _ _ _ _ _ _ h.1 _ h.2 μ hμ j
  rw [hh]
  dsimp only [μ,mixing]
  erw [FiniteLaw.integral_pi_asProbability]
  rfl

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
