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
Use all coordinates simultaneously. The fee is continuous on the
compact product and bounded by the probe count scale.
-/

def Box (L : ℕ) : Set (Kind L → ℝ) :=
  {u | ∀ i, u i ∈ Icc (probeLow i.2) (probeHigh i.2)}

lemma box_compact (L : ℕ) : IsCompact (Box L) :=
  isCompact_pi_infinite (fun _ => isCompact_Icc)

lemma box_nonempty (L : ℕ) : (Box L).Nonempty :=
  ⟨fun i => probeLow i.2, fun i => ⟨le_rfl, (probeLow_lt_high i.2).le⟩⟩

lemma box_update {L : ℕ} {u : Kind L → ℝ} (hu : u ∈ Box L) (j : Kind L) {v : ℝ}
    (hv : v ∈ Icc (probeLow j.2) (probeHigh j.2)) : Function.update u j v ∈ Box L := by
  intro i
  by_cases he : i = j
  · subst i; simpa using hv
  · rw [Function.update_of_ne he]
    exact hu i

lemma fee_bound {a b h x : ℝ} (ha : a < b) (hd : b-a ≤ 1) (hh : 0 ≤ h)
    (hx : x ∈ Icc a b) : 0 ≤ fee a b h x ∧ fee a b h x ≤ h := by
  have hc : 0 < b-a := sub_pos.mpr ha
  have h1 : (x-(a+b)/2)^2 ≤ ((b-a)/2)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
  unfold fee
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (4*h/(b-a))*((b-a)/2)^2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = h*(b-a) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right hh hd

noncomputable def feeTerm (L N : ℕ) (u : Kind L → ℝ) (i : Kind L) : ℝ :=
  fee (probeLow i.2) (probeHigh i.2) ((weights L).real {i}*scoreScale N) (u i)

noncomputable def penalty (L N : ℕ) (u : Kind L → ℝ) : ℝ := ∑' i, feeTerm L N u i

lemma feeTerm_bound (L N : ℕ) {u : Kind L → ℝ} (hu : u ∈ Box L) (i : Kind L) :
    0 ≤ feeTerm L N u i ∧ feeTerm L N u i ≤ (weights L).real {i}*scoreScale N :=
  fee_bound (probeLow_lt_high i.2) (by linarith [probeLow_pos i.2,probeHigh_lt_quarter i.2])
    (mul_nonneg (weights_pos i).le (show 0 ≤ scoreScale N from (scoreRate N).coe_nonneg)) (hu i)

lemma fee_envelope (L N : ℕ) :
    Summable (fun i => (weights L).real {i}*scoreScale N) :=
  summable_measure_real_mul _ (integrable_const _)

lemma summable_fee (L N : ℕ) {u : Kind L → ℝ} (hu : u ∈ Box L) :
    Summable (feeTerm L N u) :=
  Summable.of_nonneg_of_le (fun i => (feeTerm_bound L N hu i).1)
    (fun i => (feeTerm_bound L N hu i).2) (fee_envelope L N)

lemma continuousOn_penalty (L N : ℕ) : ContinuousOn (penalty L N) (Box L) := by
  apply continuousOn_tsum (f := fun i u => feeTerm L N u i) _ (fee_envelope L N)
  · intro i u hu
    obtain ⟨ha,hb⟩ := feeTerm_bound L N hu i
    simpa only [Real.norm_eq_abs,abs_of_nonneg ha] using hb
  · intro i
    unfold feeTerm fee
    fun_prop

lemma penalty_bound (L N : ℕ) {u : Kind L → ℝ} (hu : u ∈ Box L) :
    0 ≤ penalty L N u ∧ penalty L N u ≤ scoreScale N := by
  refine ⟨tsum_nonneg (fun i => (feeTerm_bound L N hu i).1),?_⟩
  refine ((summable_fee L N hu).tsum_le_tsum (fun i => (feeTerm_bound L N hu i).2)
    (fee_envelope L N)).trans ?_
  have hc := integral_countable (integrable_const (μ := weights L) (scoreScale N))
  simp only [smul_eq_mul,integral_const,probReal_univ,one_mul] at hc
  exact hc.ge

lemma penalty_update (L N : ℕ) {u : Kind L → ℝ} (hu : u ∈ Box L) (j : Kind L)
    {v : ℝ} (hv : v ∈ Icc (probeLow j.2) (probeHigh j.2)) :
    penalty L N (Function.update u j v) - penalty L N u =
      fee (probeLow j.2) (probeHigh j.2) ((weights L).real {j}*scoreScale N) v -
      feeTerm L N u j := by
  have hs : (fun i => if i = j then 0 else feeTerm L N (Function.update u j v) i) =
      fun i => if i = j then 0 else feeTerm L N u i := by
    ext i
    split_ifs with h
    · rfl
    · simp only [feeTerm,Function.update_of_ne h]
  unfold penalty
  rw [(summable_fee L N (box_update hu j hv)).tsum_eq_add_tsum_ite j,
    (summable_fee L N hu).tsum_eq_add_tsum_ite j,hs,add_sub_add_right_eq_sub]
  simp only [feeTerm,Function.update_self]

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
