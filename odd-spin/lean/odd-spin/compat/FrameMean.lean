-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Frame

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


variable {L N : ℕ}

def population (t : Tail L N) : ℝ := t.2.1

theorem aux_population (L N : ℕ) :
    Integrable population (auxLaw L N) ∧ (∫ t, population t ∂auxLaw L N) = scoreScale N := by
  let μ := markLaw (weights L) N
  let f := fun (n : ℕ) (_ : RootPath (Labels L (Site N)) n) => (n:ℝ)
  let r := scoreRate N
  have hm (n : ℕ) : Measurable (f n) := measurable_const
  have hi := familyLaw_integrable_bound (poissonMeasure r) (fun n => rootLaw n (fun _ => μ))
    f hm (poisson_integrable_count r) (by intro n x; exact (abs_of_nonneg (Nat.cast_nonneg n)).le)
  have he := integral_familyLaw _ _ f hm hi
  simp only [f, integral_const,probReal_univ,one_smul,poisson_mean] at he
  refine ⟨hi.comp_snd _,?_⟩
  unfold population auxLaw
  rw [integral_fun_snd (fun b : Sigma (RootPath (Labels L (Site N))) => (b.1:ℝ)),probReal_univ,one_smul]
  exact he

def plain (S : Frame L N) :=
  (FiniteLaw.pi (fun _ : Fin N => S.law)).expect (fun z =>
    backwardLog _ S.tower (gridExponents L) (S.H z))

lemma view_diff (S : Frame L N) (u : Kind L → ℝ) (t : Tail L N) (a : Fin N → S.β) :
    |view S u t (S.H a) - backwardLog _ S.tower (gridExponents L) (S.H a)| ≤ population t := by
  let D := fun (i : Labels L (Site N)) x y => direction i.1.1 (S.spinAt i.2 x) y
  let E := fun (i : Labels L (Site N)) x y => anchor i.1.1 (S.spinAt i.2 x) y
  have hg := parameterFactor_log_bound (fun i : Labels L (Site N) => i.1)
    (fun i => probeLow i.2) (fun i => probeHigh i.2) (fun i => extractionProbe i.2)
    (fun i => (probeLow_lt_high i.2).le) (fun i => probe_interval_quarter i.2)
    (fun i => extractionProbe_abs_le_quarter i.2) D E (fun _ _ _ => direction_bound _ _ _)
    (fun _ _ _ => anchor_bound _ _ _) u
  have h := root_base_bound S.tower (fun i : Labels L (Site N) => prior i.1.1)
    (gridExponents L) (gridExponents_pos L) (S.H a)
    (rootArray t.2.1 t.2.2) _ (fun _ => 1) hg
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  exact h

lemma block_diff (S : Frame L N) (u : Kind L → ℝ) (t : Tail L N) :
    |block S u t - plain S| ≤ population t := by
  unfold block plain
  rw [← FiniteLaw.expect_sub]
  exact FiniteLaw.abs_expect_le _ (view_diff S u t)

lemma block_integrable (S : Frame L N) (u : Kind L → ℝ) :
    Integrable (block S u) (auxLaw L N) := by
  have hm : Measurable (block S u) := by
    apply measurable_prodSigma (f := fun z n a => block S u (z,⟨n,a⟩))
    intro n
    exact (measurable_of_countable (fun a : RootPath (Labels L (Site N)) n =>
      block S u (⟨0,()⟩,⟨n,a⟩))).comp measurable_snd
  apply ((aux_population L N).1.add (integrable_const |plain S|)).mono'
    hm.aestronglyMeasurable
  apply ae_of_all
  intro t
  change ‖block S u t‖ ≤ population t + |plain S|
  rw [Real.norm_eq_abs]
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (block_diff S u t))

lemma avg_diff (S : Frame L N) (u : Kind L → ℝ) :
    |avg S u - plain S| ≤ scoreScale N := by
  have ht := norm_integral_le_of_norm_le (μ := auxLaw L N)
    (f := fun t => block S u t - plain S) (aux_population L N).1
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact block_diff S u t)
  simpa only [avg,Real.norm_eq_abs,integral_sub (block_integrable S u) (integrable_const _),
    integral_const,probReal_univ,one_smul,(aux_population L N).2] using ht

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
