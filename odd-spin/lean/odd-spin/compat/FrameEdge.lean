-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import FrameAccess

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]

variable {p L N : ℕ}


def expose (S : Frame L N) (u : Kind L → ℝ) (F : Table κ p)
    (t : Tail L N) (z : Fin N → S.β) (e : κ) (i : Fin (p+1) → Site N) : ℝ :=
  view S u t (fun w => S.H z w + F e (fun j => S.spinAt (i j) w))


def physicalGain (S : Frame L N) (u : Kind L → ℝ) (F : Table κ p)
    (t : Tail L N) (z : Fin N → S.β) :=
  coinMean (fun e => FiniteLaw.uniform.expect (expose S u F t z e)) - view S u t (S.H z)

def rootGain (M : Family) (u : Kind L → ℝ) (F : Table κ p) (e : κ) (z : Roots L N) :=
  sameInsertionAverage (M.tower L N) (fun i : Labels L (Site N) => prior i.1.1)
    (gridExponents L) (base M L N)
    (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    (read M N L) (p+1) (F e) z

omit [Fintype κ] [Nonempty κ] in
lemma rootGain_integrable (M : Family) (u : Kind L → ℝ) (F : Table κ p) (e : κ) :
    Integrable (rootGain (N := N) M u F e) (P M L N) := by
  have hm : Measurable (rootGain (N := N) M u F e) :=
    measurable_sameInsertionAverage _ _ _ _ _ _ (measurable_base M L N) _ _
  let B := ∑ x, |F e x|
  have hb (x) : |F e x| ≤ B :=
    Finset.single_le_sum (fun y _ => abs_nonneg (F e y)) (Finset.mem_univ x)
  apply Integrable.of_bound hm.aestronglyMeasurable B
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]
    exact sameInsertionAverage_bound _ _ _ _ _ _ (gridExponents_pos L) _ _ hb z

lemma gain_pointwise (s : (L N : ℕ) → Frame L N) (u : Kind L → ℝ) (F : Table κ p)
    (z : Roots L N) :
    physicalGain (s L N) u F z.2 (labels N z.1) =
    coinMean (fun e => rootGain (embedFrame s) u F e z) := by
  have he (e) : rootGain (embedFrame s) u F e z =
      FiniteLaw.uniform.expect (expose (s L N) u F z.2 (labels N z.1) e) -
      view (s L N) u z.2 ((s L N).H (labels N z.1)) := by
    unfold rootGain
    rw [sameInsertionAverage_eq_difference]
    rfl
  unfold physicalGain coinMean
  simp_rw [he]
  rw [FiniteLaw.expect_sub,FiniteLaw.expect_const]

def stepAvg (S : Frame L N) (G : Tail L N → (Fin N → S.β) → ℝ) :=
  ∫ t, (FiniteLaw.pi (fun _ : Fin N => S.law)).expect (G t) ∂auxLaw L N

theorem physical_step (s : (L N : ℕ) → Frame L N) (L N : ℕ)
    (u : Kind L → ℝ) (F : Table κ p) :
    inserted (embedFrame s) L N u F =
    stepAvg (s L N) (physicalGain (s L N) u F) := by
  have hi (e) := rootGain_integrable (N := N) (embedFrame s) u F e
  have hu : Integrable (fun z : Roots L N =>
      physicalGain (s L N) u F z.2 (labels N z.1)) (P (embedFrame s) L N) := by
    simp_rw [gain_pointwise s u F]
    unfold coinMean
    simp_rw [FiniteLaw.expect_uniform]
    exact (integrable_finsetSum _ (fun e _ => hi e)).div_const _
  unfold stepAvg
  rw [← embed_integral s _ hu]
  simp_rw [gain_pointwise s u F]
  exact (FiniteLaw.integral_expect FiniteLaw.uniform _
    (fun z e => rootGain (embedFrame s) u F e z) hi).symm

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
