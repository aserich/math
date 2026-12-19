-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Prescribed
public import ContactMax

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

/-!
On the same literal root law as the tree proof, we only use comparison
at the coordinate maximum, a Lipschitz bound and square-root-scale
pressure fluctuations. No independence of the maximizing data from N is needed.
-/

abbrev Kind (L : ℕ) := Spec L × ℕ
abbrev Roots (L N : ℕ) := FullRootState ℝ ℝ (Labels L (Site N)) N

noncomputable def P (M : Family) (L N : ℕ) : Measure (Roots L N) :=
  fullRootLaw (M.law L N) (M.labels L N)
     (markLaw (weights L) N) (M.rate L N) (scoreRate N)

instance P.prob (M : Family) (L N : ℕ) : IsProbabilityMeasure (P M L N) := by
  unfold P
  infer_instance

/-- All other entries fixed, vary only the parameter at j. -/
noncomputable def X (M : Family) (L N : ℕ) (u : Kind L → ℝ) (j : Kind L) :
    ℝ → Roots L N → ℝ :=
  logAt (M.tower L N) (fun i : Labels L (Site N) => prior i.1.1) (gridExponents L) (base M L N)
    (fun i => decide (i.1 = j)) (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    (fun i => probe M direction N i.1.1 i.2) (fun i => probe M anchor N i.1.1 i.2)
    (extractionProbe j.2)

def Coordinate (M : Family) (L N : ℕ) (u : Kind L → ℝ) (j : Kind L) (K : ℝ) : Prop :=
  AtMaximum (P M L N) (X M L N u j) (u j) (probeLow j.2) (probeHigh j.2)
    ((weights L).real {j}*scoreScale N) (K*Real.sqrt N)

noncomputable def error (M : Family) (L N : ℕ) (u : Kind L → ℝ) (j : Kind L) : ℝ :=
  deviation (weights L) prior (gridExponents L) direction anchor M j N u

theorem error_nonneg (M : Family) (L N : ℕ) (u : Kind L → ℝ) (j : Kind L) :
    0 ≤ error M L N u j := by
  unfold error deviation parameterError
  exact div_nonneg (fullSelectedError_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (mul_nonneg (weights_pos j).le (NNReal.coe_nonneg _))

noncomputable def coefficient (L : ℕ) (j : Kind L) (K : ℝ) : ℝ :=
  let w := (weights L).real {j}
  2*(4*w/(probeHigh j.2-probeLow j.2)+3*K+2+1/((L+1:ℕ):ℝ)⁻¹)/w

theorem bound_error (M : Family) (L N : ℕ) (u : Kind L → ℝ) (j : Kind L)
    {K : ℝ} (hN : 0 < N) (hr : scoreMargin N ≤ (probeHigh j.2-probeLow j.2)/4)
    (h : Coordinate M L N u j K) :
    error M L N u j ≤ coefficient L j K * scoreMargin N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs : 0 < scoreScale N := Real.rpow_pos_of_pos (by linarith) _
  have hx : 0 < scoreMargin N := Real.rpow_pos_of_pos (by linarith) _
  have hL : 0 < ((L+1:ℕ):ℝ)⁻¹ := by positivity
  have hw := weights_pos j
  have ha := probeLow_lt_high j.2
  obtain ⟨hp,hn',hv⟩ := at_window (P M L N) ha (mul_pos hw hs) h hx hr
  have hh {v : ℝ} (he : v ∈ Icc (probeLow j.2) (probeHigh j.2)) : |v| ≤ 1/4 :=
    (abs_of_pos ((probeLow_pos j.2).trans_le he.1)).le.trans
       (he.2.trans (probeHigh_lt_quarter j.2).le)
  have he := contact_bound (M.law L N) (M.labels L N) (markLaw (weights L) N)
    (M.rate L N) (scoreRate N) (M.tower L N) (fun i : Labels L (Site N) => prior i.1.1) (gridExponents L)
    (base M L N) (fun i => decide (i.1 = j)) (dictionaryFactor (probe M direction N)
      (probe M anchor N) u) (fun i => probe M direction N i.1.1 i.2)
    (fun i => probe M anchor N i.1.1 i.2) (extractionProbe j.2) (measurable_base M L N)
    (fun _ _ _ => direction_bound _ _ _) (fun _ _ _ => anchor_bound _ _ _)
    hL (gridExponents_lower L) (extractionProbe_abs_le_quarter j.2) (hh h.mem) hx (hh hp) (hh hn') hv
  unfold error deviation parameterError
  rw [boundParameter_eq h.mem]
  exact normalize hn hw hL he

theorem score_error_limit (M : Family) (L : ℕ)
    (Ns : ℕ → ℕ) (us : ℕ → Kind L → ℝ) (hN : Tendsto Ns atTop atTop)
    (j : Kind L) (h : ∃ K : ℝ, ∀ᶠ n in atTop, Coordinate M L (Ns n+1) (us n) j K) :
    Tendsto (fun n => error M L (Ns n+1) (us n) j) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := h
  have hs := tendsto_scoreMargin.comp (tendsto_add_atTop_nat 1 |>.comp hN)
  have hu : Tendsto (fun n => coefficient L j K*scoreMargin (Ns n+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using hs.const_mul (coefficient L j K)
  apply squeeze_zero' (Eventually.of_forall (fun n => error_nonneg _ _ _ _ _)) _ hu
  have hb : (0:ℝ)<(probeHigh j.2-probeLow j.2)/4 := by linarith [probeLow_lt_high j.2]
  filter_upwards [hK, hs.eventually (gt_mem_nhds hb)] with n hn hr
  exact bound_error M L (Ns n+1) (us n) j (by omega) hr.le hn

/-- All overlap errors on all restrictions of k+1 prescribed paths. -/
theorem trees_at_maxima (M : Family)
    (Ns : ℕ → ℕ → ℕ) (us : (L : ℕ) → ℕ → Kind L → ℝ)
    (hs : ∀ L, Tendsto (Ns L) atTop atTop)
    (h : ∀ L j, ∃ K : ℝ, ∀ᶠ n in atTop, Coordinate M L (Ns L n+1) (us L n) j K)
    (k : ℕ) :
    Tendsto (fun L => limsup (fun n => qExpect (grid (L+1) 0 (L+1))
      (physicalShapeDeviation M (Ns L n+1) L (us L n)) k (single (L+1))) atTop)
      atTop (𝓝 0) :=
  prescribed_trees M Ns us (fun L j => score_error_limit M L (Ns L) (us L) (hs L) j (h L j)) k

#print axioms trees_at_maxima

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
