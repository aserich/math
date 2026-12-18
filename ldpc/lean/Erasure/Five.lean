module
public import Erasure.Limit

@[expose] public section
namespace OnePool.Erasure.Five
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}
variable {ε u v z : ℝ}

def response (x : ℝ) := 1-(1-x)^4

def rate (x : ℝ) := x / response x ^ 2

def balancePoly (x : ℝ) := 2-(1-x)-4*(1-x)^2-7*(1-x)^3

def value (ε x : ℝ) := ε * response x ^ 3 - 3 * checkCost 5 x / 5

theorem response_deriv (x : ℝ) : HasDerivAt response (4*(1-x)^3) x := by
  convert (((hasDerivAt_id' x).const_sub 1).pow 4).const_sub 1 using 1
  · rfl
  norm_num

theorem response_pos (ha : 0 < x) (hb : x ≤ 1) : 0 < response x := by
  exact sub_pos.mpr (pow_lt_one₀ (by linarith : 0 ≤ 1-x) (by linarith) (by norm_num))

theorem rate_deriv (h : x ∈ Set.Icc (0.5:ℝ) 1) :
    HasDerivAt rate ((1-(1-x)^3*(1+7*x))/response x^3) x := by
  have ha := response_pos (show 0 < x by linarith [h.1]) h.2
  convert (hasDerivAt_id' x).div ((response_deriv x).pow 2) (pow_ne_zero _ ha.ne') using 1
  · rfl
  norm_num
  field_simp
  unfold response
  ring

theorem rate_up : StrictMonoOn rate (Set.Icc (0.5:ℝ) 1) := by
  have h (x) (hx : x ∈ Set.Icc (0.5:ℝ) 1) : 0 < deriv rate x := by
    rw [(rate_deriv hx).deriv]
    have hr := response_pos (show 0 < x by linarith [hx.1]) hx.2
    refine div_pos (sub_pos.mpr ?_) (by positivity)
    rcases le_total x 0.7 with he|he
    · refine (mul_le_mul (pow_le_pow_left₀ (by linarith [hx.2] : 0 ≤ 1-x)
        (by linarith [hx.1] : 1-x ≤ 0.5) 3) (by linarith : 1+7*x ≤ 5.9)
        (by linarith [hx.1]) (by positivity)).trans_lt (by norm_num)
    refine (mul_le_mul (pow_le_pow_left₀ (by linarith [hx.2] : 0 ≤ 1-x)
        (by linarith : 1-x ≤ 0.3) 3) (by linarith [hx.2] : 1+7*x ≤ 8)
        (by linarith) (by positivity)).trans_lt (by norm_num)
  exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx => (rate_deriv hx).continuousAt.continuousWithinAt)
    fun x hx => h _ (interior_subset hx)

theorem balance_up : StrictMonoOn balancePoly Probability := by
  intro x hx y hy hxy
  have ha : 0 ≤ 1-y := by linarith [hy.2]
  have hb : 1-y < 1-x := by linarith
  unfold balancePoly
  linarith only [hb,pow_lt_pow_left₀ hb ha (by decide : 2 ≠ (0:ℕ)),
    pow_le_pow_left₀ ha hb.le 3]


theorem root_exists : ∃ t ∈ Probability, balancePoly t = 0 := by
  apply intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) (f := balancePoly)
    (show Continuous balancePoly by unfold balancePoly;fun_prop).continuousOn
  norm_num [balancePoly,Set.mem_Icc]

def tie := root_exists.choose

def threshold := rate tie

theorem tie_mem : tie ∈ Probability := root_exists.choose_spec.1
theorem tie_eq : balancePoly tie = 0 := root_exists.choose_spec.2

theorem tie_unique (h : x ∈ Probability) : balancePoly x = 0 ↔ x = tie := by
  rw [← tie_eq]
  exact balance_up.injOn.eq_iff h tie_mem

theorem x_bracket : 0.538660 < tie ∧ tie < 0.538661 := by
  constructor
  · apply (balance_up.lt_iff_lt (by norm_num [Probability] : (0.538660:ℝ) ∈ Probability)
      tie_mem).mp
    rw [tie_eq]
    norm_num [balancePoly]
  apply (balance_up.lt_iff_lt tie_mem (by norm_num [Probability] : (0.538661:ℝ) ∈ Probability)).mp
  rw [tie_eq]
  norm_num [balancePoly]

theorem tie_high : tie ∈ Set.Icc (0.5:ℝ) 1 :=
  ⟨by linarith [x_bracket.1],tie_mem.2⟩

theorem rate_bracket : 0.590989 < threshold ∧ threshold < 0.590990 := by
  constructor
  · exact lt_trans (b := rate 0.538660) (by norm_num [rate,response])
      (rate_up (by norm_num [Set.mem_Icc]) tie_high x_bracket.1)
  exact lt_trans (b := rate 0.538661)
    (rate_up tie_high (by norm_num [Set.mem_Icc]) x_bracket.2) (by norm_num [rate,response])

theorem tie_fixed : tie = threshold * response tie^2 := by
  have hh := response_pos (show 0 < tie by linarith [tie_high.1]) tie_mem.2
  exact (div_mul_cancel₀ _ (pow_ne_zero _ hh.ne')).symm

theorem fixed_value (h : x = ε*response x^2) :
    value ε x = x^2 * balancePoly x / 5 := by
  rw [value,pow_succ (response x) 2,← mul_assoc,← h,checkCost,response,balancePoly]
  norm_num
  ring

theorem linear_value (ε : ℝ) : value ε tie = (ε-threshold)*response tie ^ 3 := by
  have ht := fixed_value tie_fixed
  rw [tie_eq,mul_zero,zero_div,value] at ht
  unfold value
  linarith

theorem val_deriv (ε x : ℝ) :
    HasDerivAt (value ε) (12*(1-x)^3*(ε*response x^2-x)) x := by
  let d := hasDerivAt_id' x
  have hc : HasDerivAt (checkCost 5) (20*x*(1-x)^3) x := by
    convert (((d.const_sub 1).pow 5).const_sub 1).sub
      ((d.const_mul 5).mul ((d.const_sub 1).pow 4)) using 1
    · ext;simp [checkCost]
    norm_num
    ring
  convert (((response_deriv x).pow 3).const_mul ε).sub ((hc.const_mul 3).div_const 5) using 1
  · rfl
  norm_num
  ring

@[simp] theorem zero_value (ε : ℝ) : value ε 0 = 0 := by
  norm_num [value,checkCost,response]

theorem endpoint (he : 0 ≤ ε) (ht : ε < 1) : value ε 1 < value ε ε := by
  have hp := sub_pos.mpr ht
  have hr : 0 ≤ 3-(1-ε)^4 := by
    linarith [show (1-ε)^4 ≤ 1 from pow_le_one₀ hp.le (by linarith)]
  have heq : value ε ε - value ε 1 = 3*(1-ε)^5/5 + ε*(1-ε)^8*(3-(1-ε)^4) := by
    unfold value checkCost response
    norm_num
    ring
  rw [← sub_pos,heq]
  positivity

theorem stationary (he : ε ∈ Probability) (hx : x ∈ Probability)
    (hm : IsMaxOn (value ε) Probability x) : x = ε*response x^2 := by
  obtain ⟨hl,hu⟩ := hx
  rcases hl.eq_or_lt with h|h
  · simp [← h,response]
  rcases hu.eq_or_lt with he'|he'
  · subst x
    rcases he.2.eq_or_lt with hε|hε
    · simp [hε,response]
    exact ((endpoint he.1 hε).not_ge (hm he)).elim
  have heq := (hm.isLocalMax (Icc_mem_nhds h he')).hasDerivAt_eq_zero (val_deriv ε x)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left
    (by have := sub_pos.mpr he';positivity))).symm

theorem maximum_branch (he : ε ∈ Probability) (hx : x ∈ Probability)
    (hm : IsMaxOn (value ε) Probability x) (h : 0 < x) :
    tie ≤ x ∧ rate x = ε := by
  have hz : value ε 0 ≤ value ε x := hm (Set.left_mem_Icc.mpr zero_le_one)
  have heq := stationary he hx hm
  rw [zero_value,fixed_value heq] at hz
  have hh : 0 ≤ balancePoly x := nonneg_of_mul_nonneg_right
    (by linarith : 0 ≤ x^2*balancePoly x) (by positivity)
  have hs := response_pos h hx.2
  exact ⟨(balance_up.le_iff_le tie_mem hx).mp (by rwa [tie_eq]),
    (div_eq_iff (by positivity : response x ^ 2 ≠ 0)).mpr heq⟩

theorem have_winner (ε : ℝ) :
    ∃ x ∈ Probability, IsMaxOn (value ε) Probability x :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (fun x _ => (val_deriv ε x).continuousAt.continuousWithinAt)

def best (ε : ℝ) := (have_winner ε).choose

def maximum (ε : ℝ) := value ε (best ε)

theorem best_mem (ε : ℝ) : best ε ∈ Probability := (have_winner ε).choose_spec.1
theorem best_max (ε : ℝ) : IsMaxOn (value ε) Probability (best ε) := (have_winner ε).choose_spec.2

theorem always_nonneg (ε : ℝ) : 0 ≤ maximum ε :=
  (zero_value ε).symm.trans_le (best_max ε (Set.left_mem_Icc.mpr zero_le_one))

theorem below (he : ε ∈ Probability) (hl : ε ≤ threshold) : maximum ε = 0 := by
  rcases (best_mem ε).1.eq_or_lt with h|h
  · rw [maximum,← h,zero_value]
  obtain ⟨hl',hu⟩ := maximum_branch he (best_mem ε) (best_max ε) h
  have hh : best ε ∈ Set.Icc (0.5:ℝ) 1 :=
    ⟨tie_high.1.trans hl',(best_mem ε).2⟩
  have ht := le_antisymm hl ((rate_up.monotoneOn tie_high hh hl').trans_eq hu)
  have heq := rate_up.injOn hh tie_high (hu.trans ht)
  rw [maximum,heq,linear_value,ht,sub_self,zero_mul]

theorem above (hl : threshold < ε) : 0 < maximum ε := by
  apply lt_of_lt_of_le _ (best_max ε tie_mem)
  rw [linear_value]
  exact mul_pos (sub_pos.mpr hl)
    (pow_pos (response_pos (by linarith [tie_high.1]) tie_mem.2) 3)

theorem high_best (he : ε ∈ Probability) (hl : threshold < ε) :
    best ε ∈ Set.Icc (0.5:ℝ) 1 ∧ tie < best ε ∧ rate (best ε) = ε := by
  have hp : 0 < best ε := lt_of_le_of_ne (best_mem ε).1 (fun h => by
    have := above hl
    rw [maximum,← h,zero_value] at this
    exact (lt_irrefl _ this))
  obtain ⟨hh,ht⟩ := maximum_branch he (best_mem ε) (best_max ε) hp
  have ht' : best ε ∈ Set.Icc (0.5:ℝ) 1 := ⟨tie_high.1.trans hh,(best_mem ε).2⟩
  exact ⟨ht',(rate_up.lt_iff_lt tie_high ht').mp (by rwa [ht]),ht⟩

theorem largest_root (he : ε ∈ Probability) (hl : threshold < ε) :
    IsGreatest {x ∈ Probability | x = ε*response x^2} (best ε) := by
  have hh := high_best he hl
  refine ⟨⟨best_mem ε,stationary he (best_mem ε) (best_max ε)⟩,?_⟩
  rintro x ⟨hx,h⟩
  by_contra! h'
  have hu : x ∈ Set.Icc (0.5:ℝ) 1 := ⟨hh.1.1.trans h'.le,hx.2⟩
  have hz : rate x = ε :=
    (div_eq_iff (pow_ne_zero 2 (response_pos (by linarith [hu.1]) hx.2).ne')).mpr h
  have := rate_up hh.1 hu h'
  rw [hh.2.2,hz] at this
  exact lt_irrefl _ this

def bits35 (i : Fin 15) : Fin 5 := ⟨i.val / 3, by omega⟩

def checks (i : Fin 15) : Fin 3 := ⟨i.val / 5, by omega⟩

def data (h : ε ∈ Probability) := fun _ : Fin 5 => bec h

theorem three (i : Fin 5) : count bits35 i = 3 := by
  fin_cases i <;> decide

theorem five (i : Fin 3) : count checks i = 5 := by
  fin_cases i <;> decide

theorem regular_scalar (ε x : ℝ) :
    scalar bits35 checks (fun _ => ε) x = value ε x := by
  have he : missed checks x = response x := by
    simp only [missed,five,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,response]
    norm_num
  simp only [scalar,atBit,five,three,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,value]
  push_cast
  ring

theorem regular_limit (he : ε ∈ Probability) :
    Tendsto (entropyBits bits35 checks (data he)) atTop (𝓝 (maximum ε)) := by
  obtain ⟨x,hx,hm,hl⟩ :=
    erasure bits35 checks (ε := fun _ => ε) (fun _ => he)
  simp_rw [regular_scalar] at hm hl
  have hh : value ε x = maximum ε := le_antisymm (best_max ε hx) (hm _ (best_mem ε))
  rwa [← hh]

end
end OnePool.Erasure.Five
