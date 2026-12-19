-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Response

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

/-!
Coupling one system sampled at many independent sites to independent
copies, allowing extra finite towers which may depend on the observable.
-/

variable {J : Type} [Fintype J] [DecidableEq J] {L N : ℕ}

/-- A finite tower with an array of observed spins. -/
structure Net (L N : ℕ) where
  α : Type
  [finite : Fintype α]
  T : KernelTower α (L+1)
  V : FinitePath α (L+1) → Site N → Spin
  inside : ∀ i, TerminalInterior L T (fun y => spin (V y i))

attribute [instance] Net.finite

def Net.one (x : Net L N) (i : Site N) : Source L :=
  ⟨x.α,x.T,fun y => x.V y i,x.inside i⟩

structure Question (L : ℕ) (J : Type) where
  β : Type
  [finite : Fintype β]
  U : KernelTower β (L+1)
  H : FinitePath β (L+1) → (J → Spin) → ℝ

attribute [instance] Question.finite

def FitsCost (Q : Question L J) (B : ℝ) : Prop := ∀ y s, |Q.H y s| ≤ B

def observe {α : Type} [Fintype α] (Q : Question L J) (T : KernelTower α (L+1))
    (V : FinitePath α (L+1) → J → Spin) :=
  backwardLog _ (KernelTower.prod _ Q.U T) (gridExponents L)
    (fun z => Q.H (pathFst _ z) (V (pathSnd _ z)))

def together (Q : Question L J) (x : Net L N) (i : J → Site N) :=
  observe Q x.T (fun y j => x.V y (i j))

def apart (Q : Question L J) (s : J → Source L) :=
  observe Q (KernelTower.pi _ (fun j => (s j).T))
    (fun y j => (s j).V (FinitePath.proj _ y j))

def togetherAvg (Q : Question L J) (x : Net L N) :=
  FiniteLaw.uniform.expect (together Q x)

structure Population (L N : ℕ) where
  α : Type
  [finite : Fintype α]
  P : FiniteLaw α
  net : α → Net L N

attribute [instance] Population.finite

def Population.law (R : Population L N) : FiniteLaw (R.α × Site N) :=
  R.P.bind (fun _ => FiniteLaw.uniform)

def Population.src (R : Population L N) (a : R.α × Site N) := (R.net a.1).one a.2

def ask (R : Population L N) (Q : Question L J) :=
  R.P.expect (fun a => togetherAvg Q (R.net a))

def predict (R : Population L N) (Q : Question L J) :=
  (FiniteLaw.pi (fun _ : J => R.law)).expect (fun z => apart Q (R.src ∘ z))

omit [Fintype J] [DecidableEq J] in
lemma observe_bound {α : Type} [Fintype α] {Q : Question L J} {B : ℝ} (h : FitsCost Q B)
    (T : KernelTower α (L+1)) (V : FinitePath α (L+1) → J → Spin) :
    |observe Q T V| ≤ B := by
  let W := KernelTower.prod _ Q.U T
  have he := backwardLog_const _ W (gridExponents L) (fun i => (gridExponents_pos L i).ne') 0
  rw [← sub_zero (observe Q T V),← he]
  exact backwardLog_stability _ W _ (gridExponents_pos L)
    (fun y => (by rw [sub_zero]; exact h _ _))

lemma together_bound {Q : Question L J} {B : ℝ} (h : FitsCost Q B)
    (x : Net L N) : |togetherAvg Q x| ≤ B :=
  FiniteLaw.abs_expect_le _ fun i => observe_bound h x.T (fun y j => x.V y (i j))

lemma predict_bound {Q : Question L J} {B : ℝ} (h : FitsCost Q B)
    (R : Population L N) : |predict R Q| ≤ B :=
  FiniteLaw.abs_expect_le _ fun _ => observe_bound h _ _

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
