module
public import Erasure.Five
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section
namespace OnePool.Erasure.Five
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x ε : ℝ}

theorem left_rate : rate 0.5 = 128/225 := by norm_num [rate,response]

theorem right_rate : rate 1 = 1 := by norm_num [rate,response]

def band := Set.Icc (128/225:ℝ) 1

theorem upper_exists (h : ε ∈ band) : ∃ t ∈ Set.Icc (0.5:ℝ) 1, rate t = ε := by
  apply intermediate_value_Icc (by norm_num : (0.5:ℝ) ≤ 1) (f := rate)
    (fun x hx => (rate_deriv hx).continuousAt.continuousWithinAt)
  rwa [left_rate,right_rate]

open Classical in
def upper (ε : ℝ) := if h : ε ∈ band then (upper_exists h).choose else 0

theorem upper_spec (h : ε ∈ band) : upper ε ∈ Set.Icc (0.5:ℝ) 1 ∧ rate (upper ε) = ε := by
  rw [upper,dite_eq_left h]
  exact (upper_exists h).choose_spec

theorem band_mem (h : ε ∈ band) : ε ∈ Probability :=
  ⟨le_trans (by norm_num) h.1,h.2⟩

theorem upper_largest (h : ε ∈ band) :
    IsGreatest {x ∈ Probability | x = ε*response x^2} (upper ε) := by
  have ⟨hx,hr⟩ := upper_spec h
  have hp := response_pos (show 0 < upper ε by linarith [hx.1]) hx.2
  refine ⟨⟨⟨by linarith [hx.1],hx.2⟩,(div_eq_iff (pow_ne_zero 2 hp.ne')).mp hr⟩,?_⟩
  rintro x ⟨ht,he⟩
  by_contra! h'
  have hu : x ∈ Set.Icc (0.5:ℝ) 1 := ⟨hx.1.trans h'.le,ht.2⟩
  have hz : rate x = ε :=
    (div_eq_iff (pow_ne_zero 2 (response_pos (by linarith [hu.1]) ht.2).ne')).mpr he
  have hi := rate_up hx hu h'
  rw [hr,hz] at hi
  exact lt_irrefl _ hi

theorem upper_continuous : ContinuousOn upper band := by
  intro ε he
  obtain ⟨hx,hr⟩ := upper_spec he
  apply tendsto_order.mpr
  constructor
  · intro l hl
    by_cases h : l < 0.5
    · filter_upwards [self_mem_nhdsWithin] with x hx'
      exact h.trans_le (upper_spec hx').1.1
    have hu : l ∈ Set.Icc (0.5:ℝ) 1 := ⟨le_of_not_gt h, hl.le.trans hx.2⟩
    have hj := (rate_up hu hx hl).trans_eq hr
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hj)] with x hx' a
    exact (rate_up.lt_iff_lt hu (upper_spec hx').1).mp (by rw [(upper_spec hx').2]; exact a)
  · intro l hl
    by_cases h : 1 < l
    · filter_upwards [self_mem_nhdsWithin] with x hx'
      exact (upper_spec hx').1.2.trans_lt h
    have hu : l ∈ Set.Icc (0.5:ℝ) 1 := ⟨hx.1.trans hl.le, le_of_not_gt h⟩
    have hj := hr.symm.trans_lt (rate_up hx hu hl)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hj)] with x hx' a
    exact (rate_up.lt_iff_lt (upper_spec hx').1 hu).mp (by rw [(upper_spec hx').2]; exact a)

theorem left_threshold : 128/225 < threshold := by linarith [rate_bracket.1]

theorem right_threshold : threshold < 1 := by linarith [rate_bracket.2]

theorem above_band : Set.Icc threshold 1 ⊆ band :=
  Set.Icc_subset_Icc_left left_threshold.le

theorem upper_max (h : ε ∈ Set.Icc threshold 1) : maximum ε = value ε (upper ε) := by
  rcases h.1.eq_or_lt with he|he
  · subst ε
    have hw := upper_spec (above_band h)
    have hq : upper threshold = tie := rate_up.injOn hw.1 tie_high hw.2
    rw [hq,linear_value,below (band_mem (above_band h)) le_rfl,sub_self,zero_mul]
  have hl := largest_root (band_mem (above_band h)) he
  rw [← hl.unique (upper_largest (above_band h))]
  rfl

theorem upper_unique (h : ε ∈ Set.Ioc threshold 1) (hx : x ∈ Probability)
    (hm : IsMaxOn (value ε) Probability x) : x = upper ε := by
  have hp : 0 < x := lt_of_le_of_ne hx.1 (by
    intro he
    have hz : maximum ε ≤ value ε x := hm (best_mem ε)
    rw [← he,zero_value] at hz
    exact (above h.1).not_ge hz)
  have he := above_band (Set.Ioc_subset_Icc_self h)
  have ⟨hl,hr⟩ := maximum_branch (band_mem he) hx hm hp
  exact rate_up.injOn ⟨tie_high.1.trans hl,hx.2⟩
    (upper_spec he).1 (hr.trans (upper_spec he).2.symm)

def extrinsic (ε : ℝ) := response (upper ε)^3

theorem extrinsic_ct : ContinuousOn extrinsic band := by
  unfold extrinsic response
  have hu := upper_continuous
  fun_prop

theorem support {a b : ℝ} (ha : a ∈ Set.Icc threshold 1) :
    (b-a)*extrinsic a ≤ maximum b - maximum a := by
  rw [upper_max ha]
  have h : value b (upper a) ≤ maximum b := best_max b (upper_largest (above_band ha)).1.1
  unfold extrinsic
  unfold value at h ⊢
  linarith only [h]

theorem selected_deriv (he : ε ∈ Set.Ioo threshold 1) :
    HasDerivAt maximum (extrinsic ε) ε := by
  have hc : ContinuousAt extrinsic ε :=
    extrinsic_ct.continuousAt (Icc_mem_nhds (left_threshold.trans he.1) he.2)
  have ht := hc.continuousWithinAt (s:={ε}ᶜ)
  have hs : ∀ᶠ t in 𝓝[≠] ε, t ∈ Set.Icc threshold 1 :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds he.1 he.2)
  have hp (t) (h : t ∈ Set.Icc threshold 1) (hne : t ≠ ε) :
      min (extrinsic ε) (extrinsic t) ≤ slope maximum ε t ∧
      slope maximum ε t ≤ max (extrinsic ε) (extrinsic t) := by
    have hl := support (b:=t) (Set.Ioo_subset_Icc_self he)
    have hr := support (b:=ε) h
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with hx|hx
    · exact ⟨min_le_of_right_le ((le_div_iff_of_neg (sub_neg.mpr hx)).mpr (by linarith)),
        le_max_of_le_left ((div_le_iff_of_neg (sub_neg.mpr hx)).mpr (by linarith))⟩
    exact ⟨min_le_of_left_le ((le_div_iff₀ (sub_pos.mpr hx)).mpr (by linarith)),
      le_max_of_le_right ((div_le_iff₀ (sub_pos.mpr hx)).mpr (by linarith))⟩
  have hh := hs.and (eventually_mem_nhdsWithin (s:={ε}ᶜ) (a:=ε))
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hh' := hh.mono (fun t h => hp t h.1 h.2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [min_self] using (tendsto_const_nhds (x:=extrinsic ε)).min ht.tendsto)
    (by simpa only [max_self] using (tendsto_const_nhds (x:=extrinsic ε)).max ht.tendsto)
    (hh'.mono fun _ h => h.1) (hh'.mono fun _ h => h.2)

theorem full_rate : maximum 1 = 2/5 := by
  have h : (1:ℝ) ∈ Set.Icc threshold 1 := ⟨right_threshold.le,le_rfl⟩
  have hw := upper_spec (above_band h)
  have he : upper 1 = 1 :=
    rate_up.injOn hw.1 (by norm_num [Set.mem_Icc]) (hw.2.trans right_rate.symm)
  rw [upper_max h, he]
  norm_num [value,checkCost,response]

theorem area : ∫ ε in threshold..1, response (upper ε)^3 = (2:ℝ)/5 := by
  have hc : ContinuousOn maximum (Set.Icc threshold 1) := by
    refine ContinuousOn.congr (f:=fun a => value a (upper a)) ?_ (fun _ h => upper_max h)
    have hu := upper_continuous.mono above_band
    simp only [value,checkCost,response]
    fun_prop
  have hi : IntervalIntegrable extrinsic volume threshold 1 :=
    (extrinsic_ct.mono above_band).intervalIntegrable_of_Icc right_threshold.le
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le right_threshold.le hc
    (fun _ h => selected_deriv h) hi
  have he := band_mem (above_band (Set.left_mem_Icc.mpr right_threshold.le))
  rw [full_rate,below he le_rfl,sub_zero] at h
  exact h

theorem response_mono : MonotoneOn response Probability := by
  intro x hx y hy hxy
  unfold response
  exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (by linarith) 4) _

def bp (ε : ℝ) : ℕ → ℝ
  | 0 => ε
  | n+1 => ε * response (bp ε n)^2

theorem iterates (he : ε ∈ band) : Tendsto (bp ε) atTop (𝓝 (upper ε)) := by
  let G := fun x => ε * response x ^ 2
  obtain ⟨hu,heq⟩ := (upper_largest he).1
  obtain ⟨hl,hr⟩ := band_mem he
  have hG (x) (hx : x ∈ Probability) : G x ≤ ε := by
    have ha : 0 ≤ response x := by
      simpa [response] using response_mono (Set.left_mem_Icc.mpr zero_le_one) hx hx.1
    exact mul_le_of_le_one_right hl (pow_le_one₀ ha (by unfold response; nlinarith [sq_nonneg ((1-x)^2)]))
  have hm : MonotoneOn G Probability := by
    intro x hx y hy hxy
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (response_mono hx hy hxy) 2) hl
    simpa [response] using response_mono (Set.left_mem_Icc.mpr zero_le_one) hx hx.1
  have hb (n) : upper ε ≤ bp ε n ∧ bp ε n ≤ ε := by
    induction n with
    | zero => exact ⟨heq.trans_le (hG _ hu),le_rfl⟩
    | succ n ih =>
      have hy : bp ε n ∈ Probability := ⟨hu.1.trans ih.1, ih.2.trans hr⟩
      exact ⟨heq.trans_le (hm hu hy ih.1),hG _ hy⟩
  have hh (n) : bp ε n ∈ Probability := ⟨hu.1.trans (hb n).1, (hb n).2.trans hr⟩
  have hd : Antitone (bp ε) := by
    apply antitone_nat_of_succ_le
    intro n
    induction n with
    | zero => exact (hb 1).2
    | succ n ih => exact hm (hh _) (hh _) ih
  have ht := tendsto_atTop_ciInf hd (show BddBelow (Set.range (bp ε)) from
    ⟨upper ε,Set.forall_mem_range.mpr (fun n => (hb n).1)⟩)
  have hx : iInf (bp ε) ∈ Probability :=
    isClosed_Icc.mem_of_tendsto ht (.of_forall hh)
  have he' : iInf (bp ε) = G (iInf (bp ε)) :=
    tendsto_nhds_unique (ht.comp (tendsto_add_atTop_nat 1))
      ((show Continuous G by unfold G response; fun_prop).continuousAt.tendsto.comp ht)
  rwa [le_antisymm ((upper_largest he).2 ⟨hx,he'⟩)
    (le_ciInf (fun n => (hb n).1))] at ht

theorem separated_curves (he : ε ∈ Set.Ioo (128/225) threshold) :
    Tendsto (bp ε) atTop (𝓝 (upper ε)) ∧ 0.5 < upper ε ∧
    0 < response (upper ε)^3 ∧ HasDerivAt maximum 0 ε := by
  have hb : ε ∈ band := ⟨he.1.le, he.2.le.trans right_threshold.le⟩
  obtain ⟨hx,hr⟩ := upper_spec hb
  refine ⟨iterates hb,(rate_up.lt_iff_lt (by norm_num [Set.mem_Icc]) hx).mp ?_,
    pow_pos (response_pos (by linarith [hx.1]) hx.2) 3,?_⟩
  · rw [left_rate,hr]; exact he.1
  refine (hasDerivAt_const ε (0:ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds he.1 he.2] with a ha
  exact below (band_mem ⟨ha.1.le,ha.2.le.trans right_threshold.le⟩) ha.2.le
end
end OnePool.Erasure.Five
