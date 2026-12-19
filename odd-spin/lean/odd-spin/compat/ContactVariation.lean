-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ContactSlope

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false


/-!
Uniform hypotheses concern changes of the base energy. No variance
or differentiability condition on the pressure is assumed.
-/

structure Controlled (M : Family) (L N : ℕ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  density : (M.rate L N:ℝ) ≤ C*N
  bound : ∃ B : ℝ, ∀ h k x y, |base M L N h k x y| ≤ B+C*k
  change : ∀ h k (j : Fin k) x z y,
    |base M L N h k x y - base M L N h k (replaceRoot k x j z) y| ≤ 2*C
  add : ∀ h k z x y, |base M L N h (k+1) (z,x) y - base M L N h k x y| ≤ C
  field : ∀ j h z k x y,
    |base M L N h k x y - base M L N (replaceRoot N h j z) k x y| ≤ C

noncomputable def deviationConstant (C : ℝ) : ℝ :=
  Real.sqrt (3*C^2*C + 3 + C^2/2)

theorem fluctuation (M : Family) (L N : ℕ) (u : Kind L → ℝ) (j : Kind L)
    {C : ℝ} (hN : 1 ≤ N) (hc : Controlled M L N C)
    (v : ℝ) (hv : v ∈ Icc (probeLow j.2) (probeHigh j.2)) :
    Integrable (X M L N u j v) (P M L N) ∧
    (∫ z, |X M L N u j v z - ∫ w, X M L N u j v w ∂P M L N| ∂P M L N)
      ≤ deviationConstant C * Real.sqrt N := by
  let D := fun i : Labels L (Site N) => probe M direction N i.1.1 i.2
  let E := fun i : Labels L (Site N) => probe M anchor N i.1.1 i.2
  let fixed := dictionaryFactor (probe M direction N) (probe M anchor N) u
  let sel := fun i : Labels L (Site N) => decide (i.1 = j)
  let f := selectedFactor sel fixed D E (extractionProbe j.2) v
  have hd : ∀ i x y, |D i x y| ≤ 1 := fun _ _ _ => direction_bound _ _ _
  have he : ∀ i x y, |E i x y| ≤ 1 := fun _ _ _ => anchor_bound _ _ _
  have hfix : ∀ i x y, |Real.log (fixed i x y)| ≤ 1 :=
    parameterFactor_log_bound (fun i : Labels L (Site N) => i.1)
      (fun i => probeLow i.2) (fun i => probeHigh i.2) (fun i => extractionProbe i.2)
      (fun i => (probeLow_lt_high i.2).le) (fun i => probe_interval_quarter i.2)
      (fun i => extractionProbe_abs_le_quarter i.2) D E hd he u
  have hf : ∀ i x y, |Real.log (f i x y)| ≤ 1 :=
    selectedFactor_log_bound sel fixed D E hfix hd he
      (extractionProbe_abs_le_quarter j.2) (in_box hv)
  let Q := fun i : Labels L (Site N) => prior i.1.1
  let G := fun h k x (n : ℕ) (y : RootPath (Labels L (Site N)) n) =>
    root (M.tower L N) Q (gridExponents L) (base M L N h k x) (rootArray n y) f
  obtain ⟨B,hb⟩ := hc.bound
  have hg (k n : ℕ) := measurable_root_base (M.tower L N) Q (gridExponents L)
    (fun z : RootPath ℝ N × RootPath ℝ k => base M L N z.1 k z.2)
    (measurable_base M L N k) f n
  have hG (h k x n y) : |G h k x n y| ≤ B+C*k+1*n :=
    root_uniform_bound (M.tower L N) Q (gridExponents L) (gridExponents_pos L)
      (base M L N h k x) (rootArray n y) f (hb h k x) hf
  have hi : MemLp (X M L N u j v) 2 (P M L N) := fullRoot_memLp_linear
    (M.law L N) (M.labels L N) (markLaw (weights L) N) (M.rate L N) (scoreRate N)
    (F := G) hg hG
  refine ⟨hi.integrable (by norm_num), (integral_deviation_le_sqrt_variance _ hi).trans ?_⟩
  have ha := variance_actual_root (M.labels L N) (markLaw (weights L) N) (M.law L N)
    (M.rate L N) (scoreRate N) (M.tower L N) Q (gridExponents L) (gridExponents_pos L)
    (base M L N) (measurable_base M L N) f hc.nonneg zero_le_one hb hf hc.change hc.add
    (fun _ => C) hc.field 0
  have hz : variance (X M L N u j v) (P M L N) ≤
      3*C^2*(M.rate L N:ℝ)+3*(scoreRate N:ℝ)+(N:ℝ)*(C^2/2) := by
    simp only [zero_mul,add_zero,abs_zero,one_pow,mul_one,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ha
    exact ha
  have hC := hc.nonneg
  unfold deviationConstant
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  refine hz.trans ?_
  have h1 := mul_le_mul_of_nonneg_left hc.density (show 0 ≤ 3*C^2 by positivity)
  have h2 : (scoreRate N:ℝ) ≤ N := scoreScale_le hN
  linarith

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
