-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Packed

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


/-- The probability data of an interpolation state at one fixed grid and
one fixed size. The N independent blocks of root randomness have the
same finite law. The probe process is kept separate. -/
structure Frame (L N : ℕ) where
  Ω : Type
  [finite : Fintype Ω]
  β : Type
  [rand : Fintype β]
  [nonempty : Nonempty β]
  tower : KernelTower Ω (L+1)
  spinAt : Site N → FinitePath Ω (L+1) → Spin
  law : FiniteLaw β
  H : (Fin N → β) → FinitePath Ω (L+1) → ℝ
  sees : ∀ i, Both L tower (spinAt i)

attribute [instance] Frame.finite Frame.rand Frame.nonempty

variable {L N : ℕ}

def embedFrame (s : (L N : ℕ) → Frame L N) : Family where
  Ω L N := (s L N).Ω
  tower L N := (s L N).tower
  read L N := (s L N).spinAt
  law L N _ := ((s L N).law.asProbability storeMark).toMeasure
  labels _ _ := Measure.dirac 0
  rate _ _ := 0
  logWeight L N h _ _ y := (s L N).H (labels N h) y
  measurable L N _ y := (measurable_labels (fun z => (s L N).H z y)).comp measurable_fst

lemma embed_supported (s : (L N : ℕ) → Frame L N) : Supported (embedFrame s) :=
  fun L N _ => (s L N).sees

def Stable (S : Frame L N) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ z i a y, |S.H z y - S.H (Function.update z i a) y| ≤ C

lemma embed_ctrl (s : (L N : ℕ) → Frame L N) {C : ℝ} (h : Stable (s L N) C) :
    Controlled (embedFrame s) L N C := by
  let S := s L N
  let B := ∑ x : (Fin N → S.β) × FinitePath S.Ω (L+1), |S.H x.1 x.2|
  have hb (z y) : |S.H z y| ≤ B :=
    Finset.single_le_sum (fun x _ => abs_nonneg (S.H x.1 x.2)) (Finset.mem_univ (z,y))
  have hc := h.1
  refine ⟨hc,?_,⟨B,fun _ _ _ _ => ?_⟩,fun _ _ _ _ _ _ => ?_,fun _ _ _ _ _ => ?_,?_⟩
  · change ((0:ℝ≥0):ℝ) ≤ C*N
    simp only [NNReal.coe_zero]; positivity
  · exact (hb _ _).trans (le_add_of_nonneg_right (by positivity))
  · change |S.H _ _ - S.H _ _| ≤ _
    rw [sub_self,abs_zero]; positivity
  · change |S.H _ _ - S.H _ _| ≤ _
    rw [sub_self,abs_zero]; exact hc
  · intro j a z k x y
    change |S.H (labels N a) y - S.H (labels N (replaceRoot N a j z)) y| ≤ C
    rw [unpack_change]
    exact h.2 _ _ _ _

/-- All the unfrozen randomness apart from the first N root labels. -/
abbrev Tail (L N : ℕ) := Sigma (RootPath ℝ) × Sigma (RootPath (Labels L (Site N)))

def auxLaw (L N : ℕ) : Measure (Tail L N) :=
  (compoundRootLaw (Measure.dirac 0) 0).prod
    (compoundRootLaw (markLaw (weights L) N) (scoreRate N))

instance aux_prob (L N : ℕ) : IsProbabilityMeasure (auxLaw L N) := by
  unfold auxLaw
  infer_instance

def view (S : Frame L N) (u : Kind L → ℝ) (t : Tail L N)
    (H : FinitePath S.Ω (L+1) → ℝ) :=
  root S.tower (fun i : Labels L (Site N) => prior i.1.1) (gridExponents L) H
    (rootArray t.2.1 t.2.2)
    (dictionaryFactor
      (fun i v x y => direction i (S.spinAt v x) y)
      (fun i v x y => anchor i (S.spinAt v x) y) u)

def block (S : Frame L N) (u : Kind L → ℝ) (t : Tail L N) :=
  (FiniteLaw.pi (fun _ : Fin N => S.law)).expect (fun z => view S u t (S.H z))

def avg (S : Frame L N) (u : Kind L → ℝ) :=
  ∫ t, block S u t ∂auxLaw L N

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
