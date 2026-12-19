-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import UnaryTower
public import Pivot

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


/- Each deterministic control argument has a finite tree realization
over an alphabet whose size may depend on the argument and the slot. -/
variable {L p : ℕ}

structure Letter (v : control L p) where
  n : Fin p → ℕ
  positive : ∀ i, 0 < n i
  U : (i : Fin p) → KernelTower (Fin (n i)) L
  D : (i : Fin p) → FinitePath (Fin (n i)) L → ℝ
  code : ∀ i, realEncode L (U i) (D i) = v.2.val i

def present (v : control L p) : Letter v := by
  choose n hn U D hc using fun i => finiteHierarchy_realization L (v.2.val i) (v.2.property i)
  exact ⟨n,hn,U,D,hc⟩

abbrev Aux (v : control L p) := (i : Fin p) → Fin ((present v).n i)

def emptyLetter (v : control L p) : Aux v := fun i => ⟨0,(present v).positive i⟩

def hidden (v : control L p) : KernelTower (Aux v) (L+1) :=
  pad (emptyLetter v) L (KernelTower.pi L (present v).U)

def pay (v : control L p) (θ : Interaction (p+1)) (s : Spin) (y : FinitePath (Aux v) (L+1)) :=
  lastCost θ v.1 s (deliver L (present v).D y)

lemma pay_bound (v : control L p) (θ : Interaction (p+1)) {B : ℝ} (hb : ∀ t, |θ t| ≤ B)
    (s : Spin) (y : FinitePath (Aux v) (L+1)) :
    |pay v θ s y| ≤ B :=
  last_bound θ _ _ _ hb

section
variable {Ω I : Type} [Fintype Ω] {A : I → Type} [∀ i,Fintype (A i)] {k : ℕ}

omit [Fintype κ] [Nonempty κ] in
theorem unary_expansion (b : Fin k → I) (T : KernelTower Ω (L+1))
    (Q : (i : I) → Fin (L+1) → FiniteLaw (A i))
    (H : FinitePath Ω (L+1) → ℝ)
    (g : (i : I) → FinitePath Ω (L+1) → FinitePath (A i) (L+1) → ℝ)
    (V : FinitePath Ω (L+1) → Spin)
    (hV : Both L T V)
    (v : control L p) (F : Table κ p) (e : κ) :
    root (KernelTower.prod (L+1) T (hidden v)) Q (gridExponents L) (fun w =>
      H (pathFst _ w) + pay v (F e) (V (pathFst _ w)) (pathSnd _ w)) b
      (fun i w => g i (pathFst _ w)) - root T Q (gridExponents L) H b g =
    edgeVal L F e
      (join v.1 (encode L
          (tilt _ (tower b _ T Q) (gridExponents L) (HeterogeneousMarks.logWeight H b g))
          (fun y => spin (V (physical b _ y)))) v.2.val) := by
  rw [expand_right b _ T (hidden v) Q _ H g (fun x y => pay v (F e) (V x) y)]
  have ht := both_tilt L b T Q (gridExponents L) (HeterogeneousMarks.logWeight H b g) V hV
  have he := unary_realize (emptyLetter v) v.1 (F e) L _
    (fun y => V (physical b _ y)) (present v).U (present v).D
    (gridExponents L) (gridExponents_pos L) (gridExponents_last L) ht
  simp only [(present v).code] at he
  exact he

end

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
