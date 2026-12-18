module

public import OddSpin.HjPatterns

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real

namespace OddSpin.HJ
noncomputable section

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι]

theorem fractional_sum (f : ι → ℝ) {r : ℝ} (hr : r ≤ 1) :
    exp (log (∑ i, exp (f i))*r) ≤ ∑ i, exp (f i*r) := by
  let L := log (∑ i, exp (f i))
  have hs : 0 < ∑ i, exp (f i) := Finset.sum_pos
    (fun _ _ => exp_pos _) Finset.univ_nonempty
  have he : exp L = ∑ i, exp (f i) := exp_log hs
  have hi (i : ι) : exp (f i-L) ≤ exp (f i*r-L*r) := by
    have hu : f i ≤ L := by
      rw [← exp_le_exp,he]
      exact Finset.single_le_sum (f:=fun i => exp (f i))
        (fun _ _ => (exp_pos _).le) (Finset.mem_univ _)
    rw [exp_le_exp]
    linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hr)]
  have hw := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)
  simp only [Real.exp_sub,← Finset.sum_div] at hw
  rw [←he,div_self (exp_pos _).ne',le_div_iff₀ (exp_pos _),one_mul] at hw
  exact hw

theorem log_tangent (f : ι → ℝ) {r : ℝ} (hr : r ≤ 1) (c : ℝ) :
    log (∑ i, exp (f i))*r ≤ (∑ i,exp (f i*r))/exp c-1+c := by
  have he := add_one_le_exp (log (∑ i, exp (f i))*r-c)
  rw [exp_sub] at he
  linarith [div_le_div_of_nonneg_right (fractional_sum f hr) (exp_pos c).le]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def fullLog (f : ι → Ω → ℝ) (w : Ω) : ℝ := log (∑ i, exp (f i w))

theorem log_bound (f : ι → Ω → ℝ) {r c : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1)
    (hi : ∀ i, Integrable (fun w => exp (f i w*r)) P)
    (hm : ∑ i, ∫ w, exp (f i w*r) ∂P ≤ exp c)
    (h0 : ∃ i, ∀ w, f i w = 0) :
    Integrable (fullLog f) P ∧ (∫ w, fullLog f w ∂P) * r ≤ c := by
  obtain ⟨i0,h0⟩ := h0
  let W := fun w => ∑ i, exp (f i w*r)
  let U := fun w => W w/exp c-1+c
  have hW : Integrable W P := integrable_finsetSum _ (fun i _ => hi i)
  have hU : Integrable U P := ((hW.div_const _).sub (integrable_const _)).add (integrable_const _)
  have hu (w : Ω) : fullLog f w * r ≤ U w := log_tangent (fun i => f i w) hr' _
  have hn (w : Ω) : 0 ≤ fullLog f w := by
    apply Real.log_nonneg
    have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => exp (f i w))
      (fun _ _ => (exp_pos _).le) (Finset.mem_univ i0)
    rwa [h0,exp_zero] at h
  have ha (i : ι) : AEMeasurable (f i) P := by
    have hv := (hi i).aemeasurable.log.div_const r
    simp only [Real.log_exp,mul_div_cancel_right₀ _ hr.ne'] at hv
    exact hv
  have hL : Integrable (fullLog f) P := by
    apply (hU.div_const r).mono'
    · unfold fullLog
      exact (Finset.aemeasurable_fun_sum _ (fun i _ => (ha i).exp)).log.aestronglyMeasurable
    · filter_upwards with w
      rw [Real.norm_eq_abs,abs_of_nonneg (hn w),le_div_iff₀ hr]
      exact hu w
  refine ⟨hL,?_⟩
  have hh := integral_mono (hL.mul_const r) hU hu
  unfold U at hh
  have hU' : Integrable (fun w => W w/exp c-1) P := (hW.div_const _).sub (integrable_const _)
  rw [integral_mul_const,integral_add hU' (integrable_const c),
    integral_sub (hW.div_const _) (integrable_const _),
    integral_const,integral_const,integral_div] at hh
  simp only [probReal_univ,one_smul,W,integral_finsetSum _ (fun i _ => hi i)] at hh
  linarith [(div_le_one (exp_pos _)).mpr hm]

variable {N : ℕ} {b : ℝ}

/-- The different selectors can be coupled arbitrarily. Only their individual
    Gaussian laws from the conditional spin sum enter this certificate. -/
structure Blocks (N : ℕ) (P : Measure Ω) where
  noise : (a : Pattern N) → Ω → Noise (nFree a)
  marginal : ∀ a, HasLaw (noise a) (law (nFree a)) P

def priorLog (b : ℝ) :=
  log (1+exp ((2+b^2)/rho b) + exp (2/rho b))

def BlockValues (b : ℝ) (G : Blocks N P) (a : Pattern N) (w : Ω) :=
  logPattern b a (G.noise a w)

def physical (b : ℝ) (G : Blocks N P) :=
  priorLog b-(∫ w, fullLog (BlockValues b G) w ∂P)/(N:ℝ)

theorem physical_bound (hb : Small b) (hN : 0 < N) (G : Blocks N P) :
    priorLog b-1-b^2/256 ≤ physical b G := by
  have hi (a : Pattern N) := powered_int N (nFree a) hb (x_nonneg hb a) (vOf b a)
  have h1 (a : Pattern N) : Integrable (fun w =>
      exp (BlockValues b G a w*rate b)) P :=
    (G.marginal a).integrable_comp (hi a)
  have h2 : (∑ a : Pattern N, ∫ w, exp (BlockValues b G a w*rate b) ∂P) ≤
      exp (N*rate b*(1+b^2/256)) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (moment_budget hb hN)
    intro a _
    exact (G.marginal a).integral_comp (hi a).aestronglyMeasurable
  have h := (log_bound _ hb.rate_pos hb.rate_one h1 h2
    ⟨fun _ => 0,fun _ => zero_log _ _⟩).2
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hu : (∫ w,fullLog (BlockValues b G) w ∂P)/(N:ℝ) ≤ 1+b^2/256 := by
    rw [div_le_iff₀ hn]
    exact le_of_mul_le_mul_right (by linarith) hb.rate_pos
  unfold physical
  linarith

end
end OddSpin.HJ

