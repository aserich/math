module

public import RowLP.Selections
public import MultiView.ManyTails

@[expose] public section

/-! A union bound with K N + 1 slopes per item. N is fixed before n grows. -/

namespace RowLP
open Finset MeasureTheory ProbabilityTheory Real MultiView.Many
noncomputable section

variable {V I Ω : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ]
  {S : Ω → Tables V I} {A : Edge V → ℝ} {t L : ℝ} {M : ℕ} (N : ℕ)

/-- Probability bound for one set including the price of selecting slopes
after seeing the data. -/
theorem test_tail (h : Moments μ S A t M) (ht : 0 ≤ t)
    {U : Finset I} (hU : U.card ≤ M) :
    μ.real {ω | (U.card : ℝ)*L < evidence N (S ω) A U} ≤
      ((Fintype.card V:ℝ)*N+1)^(Fintype.card (Edge V)*M^2) * exp (-t*((U.card : ℝ)*L)) := by
  let bad (f : GridSelection N V U) : Set Ω :=
    {ω | (U.card : ℝ)*L ≤ testValue (S ω) A (gridCoeff N f)}
  have single (f : GridSelection N V U) : μ.real (bad f) ≤ exp (-t*((U.card : ℝ)*L)) := by
    have hs (p : Item V I) : |gridCoeff N f p| ≤ 1 := by
      unfold gridCoeff
      split
      · exact gridSlope_small _ _ _
      · simp
    obtain ⟨hint, hmgf⟩ := h U hU (gridCoeff N f) hs (by
      intro p hp
      simp only [gridCoeff, hp, dite_false])
    exact (measure_ge_le_exp_mul_mgf (X := fun ω => testValue (S ω) A (gridCoeff N f))
      _ ht hint).trans (mul_le_of_le_one_right (exp_pos _).le hmgf)
  have hsub : {ω | (U.card : ℝ)*L < evidence N (S ω) A U} ⊆ ⋃ f, bad f := by
    intro ω hω
    obtain ⟨f, hf⟩ := attained_all N (S ω) A U
    exact Set.mem_iUnion.mpr ⟨f, le_trans (le_of_lt hω) hf.le⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_iUnion_fintype_le bad).trans ?_)
  refine (sum_le_sum fun f _ => single f).trans ?_
  rw [sum_const, card_univ, grid_count, nsmul_eq_mul, Nat.cast_pow, Nat.cast_add,
    Nat.cast_mul, Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp only [le_add_iff_nonneg_left]; positivity)
    (Nat.mul_le_mul_left (Fintype.card (Edge V)) (Nat.pow_le_pow_left hU 2))) (exp_pos _).le

/-- All bad object sets of one positive size. -/
theorem region_tail (h : Moments μ S A t M) (ht : 0 ≤ t) {v : ℕ}
    (hv : v ≤ M) :
    μ.real (⋃ U ∈ powersetCard v (univ : Finset I),
        {ω | (U.card : ℝ)*L < evidence N (S ω) A U}) ≤
      ((Fintype.card V:ℝ)*N+1)^(Fintype.card (Edge V)*M^2) * ((Fintype.card I : ℝ) * exp (-t*L)) ^ v := by
  let bad (U : Finset I) : Set Ω := {ω | (U.card : ℝ)*L < evidence N (S ω) A U}
  refine (measureReal_biUnion_finset_le _ bad).trans ?_
  have one (U : Finset I) (hu : U ∈ powersetCard v (univ : Finset I)) :
      μ.real (bad U) ≤ ((Fintype.card V:ℝ)*N+1)^(Fintype.card (Edge V)*M^2) * exp (-t*((v : ℝ)*L)) := by
    have e := (mem_powersetCard.mp hu).2
    have he := test_tail N (L := L) h ht (U := U) (by omega)
    unfold bad
    simpa only [e] using he
  refine (sum_le_sum one).trans ?_
  rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  have cn : ((Fintype.card I).choose v : ℝ) ≤ (Fintype.card I : ℝ)^v := by
    exact_mod_cast Nat.choose_le_pow (Fintype.card I) v
  refine (mul_le_mul_of_nonneg_right cn (by positivity)).trans ?_
  rw [show -t * ((v : ℝ)*L) = (v : ℝ)*(-t*L) by ring, Real.exp_nat_mul, mul_pow]
  exact le_of_eq (by ring)

theorem grid_tail (h : Moments μ S A t M) (ht : 0 ≤ t)
    (hbase : (Fintype.card I : ℝ)*exp (-t*L) ≤ 1) :
    μ.real {ω | ¬RowLP.Good N (S ω) A L M} ≤
      (M : ℝ)*((Fintype.card V:ℝ)*N+1)^(Fintype.card (Edge V)*M^2) * ((Fintype.card I : ℝ) * exp (-t*L)) := by
  let bad (v : ℕ) := ⋃ U ∈ powersetCard (v+1) (univ : Finset I),
    {ω | (U.card : ℝ)*L < evidence N (S ω) A U}
  have hsub : {ω | ¬RowLP.Good N (S ω) A L M} ⊆ ⋃ v ∈ range M, bad v := by
    intro ω hω
    change ¬RowLP.Good N (S ω) A L M at hω
    unfold RowLP.Good at hω
    push Not at hω
    obtain ⟨U, hu, hs⟩ := hω
    have hpos : 0 < U.card := by
      by_contra! hh
      have e : U = ∅ := card_eq_zero.mp (by omega)
      subst U
      simp [expand_evidence, itemsIn] at hs
    exact Set.mem_iUnion₂.mpr ⟨U.card-1, mem_range.mpr (by omega),
      Set.mem_iUnion₂.mpr ⟨U, mem_powersetCard.mpr ⟨subset_univ _, by omega⟩, hs⟩⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ bad).trans ?_)
  let q := (Fintype.card I : ℝ)*exp (-t*L)
  have hq : 0 ≤ q := by unfold q; positivity
  have each (v : ℕ) (hv : v ∈ range M) :
      μ.real (bad v) ≤ ((Fintype.card V:ℝ)*N+1)^(Fintype.card (Edge V)*M^2)*q := by
    refine (region_tail N (L := L) h ht (v := v+1) (mem_range.mp hv)).trans ?_
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hq (pow_le_one₀ hq hbase)) (by positivity)
  refine (sum_le_sum each).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]


open Filter Topology

/-- Fixed local budgets hold simultaneously with probability tending to one. -/
theorem grid_limit
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    (μn : ∀ n, Measure (Ωn n)) [∀ n, IsProbabilityMeasure (μn n)]
    (Sn : ∀ n, Ωn n → Tables V (Fin n)) (A : ℕ → Edge V → ℝ)
    {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) (m : ℕ)
    (laws : ∀ᶠ n : ℕ in atTop, Moments (μn n) (Sn n) (A n) (1-ε/16) m) :
    Tendsto (fun n => (μn n).real {ω | ¬RowLP.Good N (Sn n ω) (A n) ((1+ε/8)*log n) m})
      atTop (𝓝 0) := by
  let C := (m:ℝ)*((Fintype.card V:ℝ)*N+1)^(Fintype.card (Edge V)*m^2)
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp := tendsto_exp_atBot.comp (hlog.const_mul_atTop_of_neg (slope_margin he he1))
  have hlim := hexp.const_mul C
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [laws, eventually_gt_atTop (1 : ℕ)] with n h hn
  have nh : 1 < (n:ℝ) := by exact_mod_cast hn
  let L := (1+ε/8)*log n
  have hq : (Fintype.card (Fin n):ℝ)*exp (-(1-ε/16)*L) =
      exp ((1 - (1-ε/16)*(1+ε/8))*log n) := by
    rw [show (1 - (1-ε/16)*(1+ε/8))*log n =
      log n + -(1-ε/16)*L by unfold L; ring,
      exp_add, exp_log (lt_trans zero_lt_one nh), Fintype.card_fin]
  have hb : (Fintype.card (Fin n):ℝ)*exp (-(1-ε/16)*L) ≤ 1 := by
    rw [hq, exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (slope_margin he he1).le (log_pos nh).le
  have hg := grid_tail N h (by linarith) hb
  rw [hq] at hg
  exact hg

end
end RowLP
