-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ContactSlack

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false


theorem AlmostMax.coordinate {M : Family} {L N : ℕ} {u : Kind L → ℝ} {D C : ℝ}
    (hu : AlmostMax M L N u D) (hN : 1 ≤ N) (hc : Controlled M L N C) (j : Kind L) :
    Approx (P M L N) (X M L N u j) (u j) (probeLow j.2) (probeHigh j.2)
      ((weights L).real {j}*scoreScale N) (deviationConstant C * Real.sqrt N) (D * Real.sqrt N) := by
  have hf := fluctuation M L N u j hN hc
  refine ⟨hu.1 j,fun v hv => (hf v hv).1,fun v hv => (hf v hv).2,
    fun v hv => pressure_slope M L N u j (hu.1 j) hv (hf _ (hu.1 j)).1 (hf v hv).1,?_⟩
  intro v hv
  have hx : X M L N u j (u j) = sample M L N u := by
    rw [← sample_update M L N u j (hu.1 j),Function.update_eq_self]
  rw [hx,← sample_update M L N u j hv]
  change pressure M L N (Function.update u j v) - _ ≤ pressure M L N u - _ + _
  have hf' := penalty_update L N hu.1 j hv
  unfold feeTerm at hf'
  have ht := hu.2 _ (box_update hu.1 j hv)
  linarith

theorem robust_error (M : Family) (L N : ℕ) (u : Kind L → ℝ) (j : Kind L)
    {C D : ℝ} (hN : 0 < N) (hr : scoreMargin N ≤ (probeHigh j.2-probeLow j.2)/8)
    (hd : D * (scoreMargin N)^2 ≤ (weights L).real {j} * (probeHigh j.2-probeLow j.2)/16)
    (hc : Controlled M L N C) (hu : AlmostMax M L N u D) :
    error M L N u j ≤ coefficient L j (deviationConstant C + D/3) * scoreMargin N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs : 0 < scoreScale N := Real.rpow_pos_of_pos (by linarith) _
  have hx : 0 < scoreMargin N := Real.rpow_pos_of_pos (by linarith) _
  have hL : 0 < ((L+1:ℕ):ℝ)⁻¹ := by positivity
  have hw := weights_pos j
  have ha := probeLow_lt_high j.2
  have heq : (scoreMargin N)^2*scoreScale N = Real.sqrt N := by
    unfold scoreMargin scoreScale
    have hn' : 0 < (N:ℝ) := by linarith
    rw [← Real.rpow_mul_natCast hn'.le,← Real.rpow_add hn',Real.sqrt_eq_rpow]
    norm_num
  have hd' : D*Real.sqrt N ≤ (weights L).real {j} * scoreScale N *
      (probeHigh j.2-probeLow j.2)/16 := by
    rw [← heq]
    linarith [mul_le_mul_of_nonneg_right hd hs.le]
  have h := hu.coordinate hN hc j
  obtain ⟨hp,hn',hv⟩ := near_window (P M L N) ha (mul_pos hw hs) hd' h hx hr
  have he := contact_bound (M.law L N) (M.labels L N) (markLaw (weights L) N)
    (M.rate L N) (scoreRate N) (M.tower L N) (fun i : Labels L (Site N) => prior i.1.1) (gridExponents L)
    (base M L N) (fun i => decide (i.1 = j)) (dictionaryFactor (probe M direction N)
      (probe M anchor N) u) (fun i => probe M direction N i.1.1 i.2)
    (fun i => probe M anchor N i.1.1 i.2) (extractionProbe j.2) (measurable_base M L N)
    (fun _ _ _ => direction_bound _ _ _) (fun _ _ _ => anchor_bound _ _ _)
    hL (gridExponents_lower L) (extractionProbe_abs_le_quarter j.2) (in_box h.mem) hx
    (in_box hp) (in_box hn') hv
  unfold error deviation parameterError
  rw [boundParameter_eq h.mem]
  apply normalize hn hw hL
  exact he.trans (le_of_eq (by
    rw [show (scoreRate N:ℝ) = scoreScale N from rfl]
    unfold scoreMargin scoreScale
    ring))

def NearSequence (M : Family) (Ns : ℕ → ℕ → ℕ) (us : (L : ℕ) → ℕ → Kind L → ℝ) : Prop :=
  ∀ L, ∃ C D : ℝ, ∀ᶠ n in atTop,
    Controlled M L (Ns L n+1) C ∧ AlmostMax M L (Ns L n+1) (us L n) D

theorem NearSequence.limit {M : Family}
    {Ns : ℕ → ℕ → ℕ} {us : (L : ℕ) → ℕ → Kind L → ℝ}
    (h : NearSequence M Ns us) (hN : ∀ L, Tendsto (Ns L) atTop atTop)
    (L : ℕ) (j : Kind L) :
    Tendsto (fun n => error M L (Ns L n+1) (us L n) j) atTop (𝓝 0) := by
  obtain ⟨C,D,hK⟩ := h L
  let K := deviationConstant C + D/3
  have hs := tendsto_scoreMargin.comp (tendsto_add_atTop_nat 1 |>.comp (hN L))
  have hu : Tendsto (fun n => coefficient L j K*scoreMargin (Ns L n+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using hs.const_mul (coefficient L j K)
  have hd : Tendsto (fun n => D*(scoreMargin (Ns L n+1))^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_pow (by decide : 2 ≠ 0),mul_zero] using (hs.pow 2).const_mul D
  apply squeeze_zero' (Eventually.of_forall (fun n => error_nonneg _ _ _ _ _)) _ hu
  have hp := sub_pos.mpr (probeLow_lt_high j.2)
  have hw := weights_pos j
  have hb : (0:ℝ)<(probeHigh j.2-probeLow j.2)/8 := by positivity
  have he : (0:ℝ)<(weights L).real {j}*(probeHigh j.2-probeLow j.2)/16 := by positivity
  filter_upwards [hK, hs.eventually (gt_mem_nhds hb), hd.eventually (gt_mem_nhds he)]
    with n hn hr hd
  exact robust_error M L (Ns L n+1) (us L n) j (by omega) hr.le hd.le hn.1 hn.2

theorem reservoir_insertion (M : Family) (hV : Supported M)
    (Ns : ℕ → ℕ → ℕ) (us : (L : ℕ) → ℕ → Kind L → ℝ)
    (hs : ∀ L, Tendsto (Ns L) atTop atTop) (h : NearSequence M Ns us)
    (a : ℕ) (F : ℕ → ℕ → (Fin a → Spin) → ℝ) {D : ℝ} (hD : 0≤D) (hF : ∀ L n s, |F L n s|≤D) :
    Tendsto (fun L => limsup (fun n =>
      |insertionLog M (Ns L n+1) L (us L n) a (F L n)-
        trialLog L (trial M (Ns L n+1) L (us L n))
          (fun i => gridExponents L i.castSucc) (FiniteLaw.spinLog (F L n))|) atTop)
      atTop (𝓝 0) :=
  insertionLog_of_errors M hV Ns us (h.limit hs) a F hD hF

#print axioms reservoir_insertion

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
