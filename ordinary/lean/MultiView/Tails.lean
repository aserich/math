module

public import MultiView.Selections
public import MultiView.Stability
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
Finite-sample reduction. A uniform upper bound on the exponential moment
of every fixed affine test controls the data-dependent choice, all object
subsets and all fractional assignments. No independence of tests is assumed.
-/

namespace MultiView.Three
open Finset MeasureTheory ProbabilityTheory Real
noncomputable section

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ]
  {S : Ω → Tables I} {A B D t L : ℝ} {M : ℕ}

/-- Exponential moments of all bounded fixed tests supported on ≤ M objects. -/
def Moments (μ : Measure Ω) (S : Ω → Tables I) (A B D t : ℝ) (M : ℕ) : Prop :=
  ∀ U : Finset I, U.card ≤ M → ∀ a : Item I → ℝ,
    (∀ p, |a p| ≤ 1) → (∀ p, p ∉ itemsIn U → a p = 0) →
    let X := fun ω => testValue (S ω) A B D a
    Integrable (fun ω => exp (t * X ω)) μ ∧ mgf X μ t ≤ 1

/-- Probability bound for one set including the price of selecting slopes
after seeing the data. -/
theorem evidence_tail (h : Moments μ S A B D t M) (ht : 0 ≤ t)
    {U : Finset I} (hU : U.card ≤ M) :
    μ.real {ω | (U.card : ℝ)*L < evidence (S ω) A B D U} ≤
      3^(3*M^2) * exp (-t*((U.card : ℝ)*L)) := by
  let bad (f : Selection U) : Set Ω :=
    {ω | (U.card : ℝ)*L ≤ testValue (S ω) A B D (coeff f)}
  have single (f : Selection U) : μ.real (bad f) ≤ exp (-t*((U.card : ℝ)*L)) := by
    have hs (p : Item I) : |coeff f p| ≤ 1 := by
      unfold coeff
      split
      · exact slope_small _ _
      · simp
    obtain ⟨hint, hmgf⟩ := h U hU (coeff f) hs (by
      intro p hp
      simp only [coeff, hp, dite_false])
    exact (measure_ge_le_exp_mul_mgf (X := fun ω => testValue (S ω) A B D (coeff f))
      _ ht hint).trans (mul_le_of_le_one_right (exp_pos _).le hmgf)
  have hsub : {ω | (U.card : ℝ)*L < evidence (S ω) A B D U} ⊆ ⋃ f, bad f := by
    intro ω hω
    obtain ⟨f, hf⟩ := select_terms (S ω) A B D U
    exact Set.mem_iUnion.mpr ⟨f, le_trans (le_of_lt hω) hf.le⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_iUnion_fintype_le bad).trans ?_)
  refine (sum_le_sum fun f _ => single f).trans ?_
  rw [sum_const, card_univ, selection_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hU 2))) (exp_pos _).le

/-- All bad object sets of one positive size. -/
theorem size_tail (h : Moments μ S A B D t M) (ht : 0 ≤ t) {v : ℕ}
    (hv : v ≤ M) :
    μ.real (⋃ U ∈ powersetCard v (univ : Finset I),
        {ω | (U.card : ℝ)*L < evidence (S ω) A B D U}) ≤
      3^(3*M^2) * ((Fintype.card I : ℝ) * exp (-t*L)) ^ v := by
  let bad (U : Finset I) : Set Ω := {ω | (U.card : ℝ)*L < evidence (S ω) A B D U}
  refine (measureReal_biUnion_finset_le _ bad).trans ?_
  have one (U : Finset I) (hu : U ∈ powersetCard v (univ : Finset I)) :
      μ.real (bad U) ≤ 3^(3*M^2) * exp (-t*((v : ℝ)*L)) := by
    have e := (mem_powersetCard.mp hu).2
    have he := evidence_tail (L := L) h ht (U := U) (by omega)
    unfold bad
    simpa only [e] using he
  refine (sum_le_sum one).trans ?_
  rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  have cn : ((Fintype.card I).choose v : ℝ) ≤ (Fintype.card I : ℝ)^v := by
    exact_mod_cast Nat.choose_le_pow (Fintype.card I) v
  refine (mul_le_mul_of_nonneg_right cn (by positivity)).trans ?_
  rw [show -t * ((v : ℝ)*L) = (v : ℝ)*(-t*L) by ring, Real.exp_nat_mul, mul_pow]
  exact le_of_eq (by ring)

theorem good_tail (h : Moments μ S A B D t M) (ht : 0 ≤ t)
    (hbase : (Fintype.card I : ℝ)*exp (-t*L) ≤ 1) :
    μ.real {ω | ¬Good (S ω) A B D L M} ≤
      (M : ℝ)*3^(3*M^2) * ((Fintype.card I : ℝ) * exp (-t*L)) := by
  let bad (v : ℕ) := ⋃ U ∈ powersetCard (v+1) (univ : Finset I),
    {ω | (U.card : ℝ)*L < evidence (S ω) A B D U}
  have hsub : {ω | ¬Good (S ω) A B D L M} ⊆ ⋃ v ∈ range M, bad v := by
    intro ω hω
    change ¬Good (S ω) A B D L M at hω
    unfold Good at hω
    push Not at hω
    obtain ⟨U, hu, hs⟩ := hω
    have hpos : 0 < U.card := by
      by_contra! hh
      have e : U = ∅ := card_eq_zero.mp (by omega)
      subst U
      simp [evidence_decomp, itemsIn] at hs
    exact Set.mem_iUnion₂.mpr ⟨U.card-1, mem_range.mpr (by omega),
      Set.mem_iUnion₂.mpr ⟨U, mem_powersetCard.mpr ⟨subset_univ _, by omega⟩, hs⟩⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ bad).trans ?_)
  let q := (Fintype.card I : ℝ)*exp (-t*L)
  have hq : 0 ≤ q := by unfold q; positivity
  have each (v : ℕ) (hv : v ∈ range M) :
      μ.real (bad v) ≤ 3^(3*M^2)*q := by
    refine (size_tail (L := L) h ht (v := v+1) (mem_range.mp hv)).trans ?_
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hq (pow_le_one₀ hq hbase)) (by positivity)
  refine (sum_le_sum each).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]


/-- Positive slack for every fixed signal margin in (0,1]. -/
theorem slope_margin {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    1 - (1-ε/16)*(1+ε/8) < 0 := by
  nlinarith

/-- A finite sample theorem. The right side is useful asymptotically,
not intended as a tight numerical estimate at small n. -/
theorem stable_failure_bound {ε η : ℝ} {r : ℕ}
    (he : 0 < ε) (he1 : ε ≤ 1) (hr : 16 ≤ (r : ℝ)*ε)
    (hn : 1 < (Fintype.card I : ℝ))
    (hh : η ≤ ε/16*log (Fintype.card I))
    (hAB : (4+3*ε/2)*log (Fintype.card I) ≤ A+B)
    (hAD : (4+3*ε/2)*log (Fintype.card I) ≤ A+D)
    (hBD : (4+3*ε/2)*log (Fintype.card I) ≤ B+D)
    (h : Moments μ S A B D (1-ε/16) (3^(r+1))) :
    μ.real {ω | ¬Stable (transformed (S ω) A B D) η} ≤
      let m := (3^(r+1) : ℕ)
      (m : ℝ)*3^(3*m^2) * exp ((1 - (1-ε/16)*(1+ε/8))*log (Fintype.card I)) := by
  let L := (1+ε/8)*log (Fintype.card I)
  have hq : (Fintype.card I : ℝ)*exp (-(1-ε/16)*L) =
      exp ((1 - (1-ε/16)*(1+ε/8))*log (Fintype.card I)) := by
    rw [show (1 - (1-ε/16)*(1+ε/8))*log (Fintype.card I) =
      log (Fintype.card I) + -(1-ε/16)*L by unfold L; ring,
      exp_add, exp_log (lt_trans zero_lt_one hn)]
  have hb : (Fintype.card I : ℝ)*exp (-(1-ε/16)*L) ≤ 1 := by
    rw [hq, exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (slope_margin he he1).le (log_pos hn).le
  have hg := good_tail h (by linarith) hb
  rw [hq] at hg
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hg
  intro ω hfail hgood
  exact hfail (stable_at_margin he he1 (log_pos hn) hr hAB hAD hBD hgood hh)

open Filter Topology

/-- An asymptotic implication for any sequence of probability spaces.
    Failure is bounded in outer probability, avoiding measurability
    assumptions about the output of an optimization algorithm. -/
theorem stable_failure_tendsto
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    (μn : ∀ n, Measure (Ωn n)) [∀ n, IsProbabilityMeasure (μn n)]
    (Sn : ∀ n, Ωn n → Tables (Fin n)) (a b d : ℕ → ℝ)
    {ε : ℝ} {r : ℕ} (he : 0 < ε) (he1 : ε ≤ 1) (hr : 16 ≤ (r : ℝ)*ε)
    (η : ℕ → ℝ) (tol : ∀ᶠ n : ℕ in atTop, η n ≤ ε/16*log n)
    (laws : ∀ᶠ n : ℕ in atTop,
      (4+3*ε/2)*log n ≤ a n+b n ∧
      (4+3*ε/2)*log n ≤ a n+d n ∧
      (4+3*ε/2)*log n ≤ b n+d n ∧
      Moments (μn n) (Sn n) (a n) (b n) (d n) (1-ε/16) (3^(r+1))) :
    Tendsto (fun n => (μn n).real {ω | ¬Stable (transformed (Sn n ω) (a n) (b n) (d n)) (η n)})
      atTop (𝓝 0) := by
  let m := (3^(r+1) : ℕ)
  let C := (m : ℝ)*3^(3*m^2)
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp := tendsto_exp_atBot.comp (hlog.const_mul_atTop_of_neg (slope_margin he he1))
  have hlim := hexp.const_mul C
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [laws, tol, eventually_gt_atTop (1 : ℕ)] with n h htt hn
  obtain ⟨hab, had, hbd, hm⟩ := h
  have nh : 1 < (n : ℝ) := by exact_mod_cast hn
  have hf := stable_failure_bound (η := η n) he he1 hr (by simpa using nh)
    (by simpa using htt)
    (by simpa using hab) (by simpa using had) (by simpa using hbd) hm
  simpa only [Fintype.card_fin, Function.comp_apply, C, m] using hf

/-- An asymptotic implication for any sequence of probability spaces.
    Failure is bounded in outer probability, avoiding measurability
    assumptions about the output of an optimization algorithm. -/
theorem failure_tendsto
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    (μn : ∀ n, Measure (Ωn n)) [∀ n, IsProbabilityMeasure (μn n)]
    (Sn : ∀ n, Ωn n → Tables (Fin n)) (a b d : ℕ → ℝ)
    {ε : ℝ} {r : ℕ} (he : 0 < ε) (he1 : ε ≤ 1) (hr : 16 ≤ (r : ℝ)*ε)
    (laws : ∀ᶠ n : ℕ in atTop,
      (4+3*ε/2)*log n ≤ a n+b n ∧
      (4+3*ε/2)*log n ≤ a n+d n ∧
      (4+3*ε/2)*log n ≤ b n+d n ∧
      Moments (μn n) (Sn n) (a n) (b n) (d n) (1-ε/16) (3^(r+1))) :
    Tendsto (fun n => (μn n).real {ω | ¬Recovers (transformed (Sn n ω) (a n) (b n) (d n))})
      atTop (𝓝 0) := by
  have htol : ∀ᶠ n : ℕ in atTop, (0:ℝ) ≤ ε/16*log n := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    exact mul_nonneg (by positivity) (log_pos (show 1 < (n : ℝ) by exact_mod_cast hn)).le
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (stable_failure_tendsto μn Sn a b d he he1 hr (fun _ => 0) htol laws)
  refine Eventually.of_forall fun n => measureReal_mono ?_ (measure_ne_top _ _)
  intro x hbad hs
  exact hbad (hs.exact le_rfl)

end
end MultiView.Three
