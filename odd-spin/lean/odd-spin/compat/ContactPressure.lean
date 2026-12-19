-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ContactVariation

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false


/-!
Continuity in the entire countable product of probe amplitudes.
-/

noncomputable def sample (M : Family) (L N : ℕ) (u : Kind L → ℝ) (z : Roots L N) : ℝ :=
  root (M.tower L N) (fun i : Labels L (Site N) => prior i.1.1) (gridExponents L)
    (base M L N z.1 z.2.1.1 z.2.1.2) (rootArray z.2.2.1 z.2.2.2)
    (dictionaryFactor (probe M direction N) (probe M anchor N) u)

noncomputable def pressure (M : Family) (L N : ℕ) (u : Kind L → ℝ) : ℝ :=
  ∫ z, sample M L N u z ∂P M L N

lemma sample_update (M : Family) (L N : ℕ) (u : Kind L → ℝ) (j : Kind L)
    {v : ℝ} (hv : v ∈ Icc (probeLow j.2) (probeHigh j.2)) :
    sample M L N (Function.update u j v) = X M L N u j v := by
  ext z
  unfold sample X logAt
  congr 1
  funext i x y
  unfold dictionaryFactor parameterFactor selectedFactor
  by_cases h : i.1 = j
  · simp only [h,Function.update_self,decide_true,ite_true,boundParameter_eq hv]
  · simp only [h,Function.update_of_ne h,decide_false,Bool.false_eq_true,ite_false]

lemma sample_measurable (M : Family) (L N : ℕ) (u : Kind L → ℝ) :
    Measurable (sample M L N u) := by
  let f := dictionaryFactor (probe M direction N) (probe M anchor N) u
  let Q := fun i : Labels L (Site N) => prior i.1.1
  let G := fun h k x (n : ℕ) (y : RootPath (Labels L (Site N)) n) =>
    root (M.tower L N) Q (gridExponents L) (base M L N h k x) (rootArray n y) f
  exact measurable_packRoot (F := G) (fun k n => measurable_root_base (M.tower L N) Q
    (gridExponents L) (fun z : RootPath ℝ N × RootPath ℝ k => base M L N z.1 k z.2)
    (measurable_base M L N k) f n)

lemma sample_continuous (M : Family) (L N : ℕ) (z : Roots L N) :
    Continuous (fun u => sample M L N u z) := by
  let xs := rootArray z.2.2.1 z.2.2.2
  let Q := fun i : Labels L (Site N) => prior i.1.1
  let G := fun u => HeterogeneousMarks.logWeight (base M L N z.1 z.2.1.1 z.2.1.2) xs
    (dictionaryFactor (probe M direction N) (probe M anchor N) u)
  rw [continuous_iff_continuousAt]
  intro u
  apply tendsto_backwardLog (L+1) (tower xs (L+1) (M.tower L N) Q) (gridExponents L) G (G u)
  intro x
  suffices hc : Continuous (fun v => G v x) from hc.continuousAt
  dsimp only [G,HeterogeneousMarks.logWeight]
  refine continuous_const.add (continuous_finsetSum _ (fun i _ => ?_))
  apply Continuous.log
  · unfold dictionaryFactor parameterFactor boundParameter
    fun_prop
  · intro v
    unfold dictionaryFactor parameterFactor
    apply ne_of_gt
    refine lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) ?_
    apply affine_two_lower
    · exact direction_bound _ _ _
    · exact anchor_bound _ _ _
    · exact extractionProbe_abs_le_quarter _
    · exact in_box (boundParameter_mem (probeLow_lt_high _).le _)

theorem pressure_continuous (M : Family) (L N : ℕ)
    {C : ℝ} (hc : Controlled M L N C) : Continuous (pressure M L N) := by
  obtain ⟨B,hb⟩ := hc.bound
  let D := fun z : Roots L N => |B|+C*z.2.1.1+(z.2.2.1:ℝ)
  let F := fun (_ : RootPath ℝ N) (k : ℕ) (_ : RootPath ℝ k)
    (n : ℕ) (_ : RootPath (Labels L (Site N)) n) => |B|+C*k+(n:ℝ)
  have hc' := hc.nonneg
  have hi : Integrable D (P M L N) := by
    refine (fullRoot_memLp_linear (M.law L N) (M.labels L N) (markLaw (weights L) N)
      (M.rate L N) (scoreRate N) (F := F) (fun _ _ => measurable_const)
      (B := |B|) (C := C) (D := 1) ?_).integrable (by norm_num)
    intro h k x n y
    dsimp only [F]
    rw [abs_of_nonneg (by positivity),one_mul]
  apply continuous_of_dominated (F := sample M L N) (μ := P M L N) (bound := D)
    (fun u => (sample_measurable M L N u).aestronglyMeasurable) _ hi
    (ae_of_all _ (sample_continuous M L N))
  intro u
  refine ae_of_all _ (fun z => ?_)
  rw [Real.norm_eq_abs]
  have hu := parameterFactor_log_bound (fun i : Labels L (Site N) => i.1)
    (fun i => probeLow i.2) (fun i => probeHigh i.2) (fun i => extractionProbe i.2)
    (fun i => (probeLow_lt_high i.2).le) (fun i => probe_interval_quarter i.2)
    (fun i => extractionProbe_abs_le_quarter i.2)
    (fun i => probe M direction N i.1.1 i.2) (fun i => probe M anchor N i.1.1 i.2)
    (fun _ _ _ => direction_bound _ _ _) (fun _ _ _ => anchor_bound _ _ _) u
  refine (root_uniform_bound (M.tower L N) (fun i : Labels L (Site N) => prior i.1.1)
    (gridExponents L) (gridExponents_pos L) (base M L N z.1 z.2.1.1 z.2.1.2)
    (rootArray z.2.2.1 z.2.2.2) _ (hb _ _ _) hu).trans ?_
  unfold D
  rw [one_mul]
  gcongr
  exact le_abs_self _

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
