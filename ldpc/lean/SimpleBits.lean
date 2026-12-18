import SimpleCoding
open OnePool OnePool.Erasure Selection Sockets Finset Filter Real MeasureTheory Topology
noncomputable section
namespace Codes.Simple
open scoped Classical
variable {n k d m : ℕ} {a b x ε : ℝ} 

def lawMean (v : Fin k → Fin d) (w : Fin k → Fin m) (n : ℕ) (h : ε ∈ Probability)
    (G : Matching n k → Mask n d → ℝ) :=
  (restricted v w n).E (fun σ => (eraseMask h n d).E (G σ))

def bySize_simple (v : Fin k → Fin d) (w : Fin k → Fin m)
    (h : ε ∈ Probability) (n : ℕ) :=
  lawMean v w n h (nullity v w) / n / d

def marginal_simple (v : Fin k → Fin d) (w : Fin k → Fin m)
    (h : ε ∈ Probability) (n : ℕ) :=
  lawMean v w n h (leverage v w) / n / d

def bitError_simple (v : Fin k → Fin d) (w : Fin k → Fin m)
    (h : ε ∈ Probability) (n : ℕ) :=
  lawMean v w n h (freeCount v w) / n / d / 2

theorem by_size_simple (v : Fin k → Fin d) (w : Fin k → Fin m)
    (h : ε ∈ Probability) (n : ℕ) :
    bySize_simple v w h n = entropySimple v w (fun _ => bec h) n := by
  simp only [bySize_simple,lawMean,← mean_nullity,Selection.Dist.div,entropySimple,prior]
  unfold memory
  ring

theorem bayes_simple (v : Fin k → Fin d) (w : Fin k → Fin m)
    (h : ε ∈ Probability) (n : ℕ) : bitError_simple v w h n = ε*marginal_simple v w h n/2 := by
  simp only [bitError_simple,marginal_simple,lawMean,expected_free,Selection.Dist.left]
  ring


theorem envelope_simple (v : Fin k → Fin d) (w : Fin k → Fin m)
    (ha : a ∈ Probability) (hb : b ∈ Probability) (hu : a ≤ b) (n : ℕ) :
    (b-a)*marginal_simple v w ha n ≤ bySize_simple v w hb n - bySize_simple v w ha n ∧
    bySize_simple v w hb n - bySize_simple v w ha n ≤ (b-a)*marginal_simple v w hb n := by
  let p := restricted v w n
  have hl := p.mono (fun σ => (mask_secant v w σ ha hb hu).1)
  have hr := p.mono (fun σ => (mask_secant v w σ ha hb hu).2)
  rw [Selection.Dist.sub,Selection.Dist.left] at hl hr
  simp only [bySize_simple,marginal_simple,lawMean,← sub_div,← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hl (by positivity)) (by positivity),
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hr (by positivity)) (by positivity)⟩

theorem marginal_nonneg_simple (v : Fin k → Fin d) (w : Fin k → Fin m)
    (h : ε ∈ Probability) (n : ℕ) : 0 ≤ marginal_simple v w h n := by
  have he {I : Type} [Fintype I] (p : Selection.Dist I) {g : I → ℝ} (hg : ∀ i, 0 ≤ g i) :
      0 ≤ p.E g := (p.const 0).symm.trans_le (p.mono hg)
  refine div_nonneg (div_nonneg (he _ fun σ => he _ fun s => ?_) (by positivity)) (by positivity)
  unfold leverage additional
  exact sum_nonneg fun _ _ => by split <;> norm_num
theorem size_limit_simple (he : ε ∈ Probability) :
    Tendsto (bySize_simple bits36 checks he) atTop (𝓝 (maximum ε)) := by
  rw [funext (by_size_simple bits36 checks he)]
  exact entropy_transfer _ _ _ (fun _ => bec_sym he) (regular_limit he)

theorem secant_left_simple (ha : a ∈ Probability) (hb : b ∈ Probability) (hl : a < b)
    (hx : x*(b-a) < maximum b - maximum a) :
    ∀ᶠ n in atTop, x < marginal_simple bits36 checks hb n := by
  filter_upwards [((size_limit_simple hb).sub (size_limit_simple ha)).eventually
    (Ioi_mem_nhds hx)] with n hn
  change x*(b-a) < bySize_simple bits36 checks hb n - bySize_simple bits36 checks ha n at hn
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hl.le)
  rw [mul_comm _ x]
  exact hn.trans_le (envelope_simple bits36 checks ha hb hl.le n).2

theorem secant_right_simple (ha : a ∈ Probability) (hb : b ∈ Probability) (hl : a < b)
    (hx : maximum b - maximum a < x*(b-a)) :
    ∀ᶠ n in atTop, marginal_simple bits36 checks ha n < x := by
  filter_upwards [((size_limit_simple hb).sub (size_limit_simple ha)).eventually
    (Iio_mem_nhds hx)] with n hn
  change bySize_simple bits36 checks hb n - bySize_simple bits36 checks ha n < x*(b-a) at hn
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hl.le)
  rw [mul_comm _ x]
  exact lt_of_le_of_lt (envelope_simple bits36 checks ha hb hl.le n).1 hn

theorem extrinsic_zero_simple (he : ε ∈ Probability) (hl : ε < threshold) :
    Tendsto (marginal_simple bits36 checks he) atTop (𝓝 0) := by
  have ht : threshold ∈ Probability :=
    ⟨by linarith [rate_bracket.1],by linarith [rate_bracket.2]⟩
  apply tendsto_order.mpr
  constructor
  · exact fun _ ha => Eventually.of_forall fun _ => ha.trans_le (marginal_nonneg_simple _ _ _ _)
  intro x hx
  apply secant_right_simple he ht hl
  rw [below ht le_rfl,below he hl.le,sub_zero]
  exact mul_pos hx (sub_pos.mpr hl)

theorem extrinsic_positive_simple (he : ε ∈ Probability) (hl : threshold < ε) (hu : ε < 1) :
    Tendsto (marginal_simple bits36 checks he) atTop (𝓝 (Erasure.slope (best ε))) := by
  obtain ⟨hx,ht,hb⟩ := high_best he hl
  have hx' : best ε < 1 := lt_of_le_of_ne hx.2 (fun h => by
    rw [h,show rate 1 = 1 by norm_num [rate,Erasure.response]] at hb
    exact hu.ne hb.symm)
  have hc : Continuous Erasure.slope := by unfold Erasure.slope Erasure.response;fun_prop
  have hm : ∀ᶠ x in 𝓝 (best ε), x ∈ Set.Ioo tie 1 := Ioo_mem_nhds ht hx'
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb' => ?_⟩
  · have hh : ∀ᶠ x in 𝓝 (best ε), a < Erasure.slope x := hc.continuousAt.eventually (Ioi_mem_nhds ha)
    obtain ⟨x,⟨h,h'⟩,hlt⟩ := (((hm.and hh).filter_mono
      (nhdsWithin_le_nhds (s := Set.Iio (best ε)))).and self_mem_nhdsWithin).exists
    obtain ⟨⟨hxl,hxu⟩,heq⟩ := open_range h
    have hhx : rate x < ε :=
      (rate_up ⟨tie_high.1.trans h.1.le,h.2.le⟩ hx hlt).trans_eq hb
    apply secant_left_simple (show rate x ∈ Probability from
      ⟨by linarith [rate_bracket.1],hxu.le⟩) he hhx
    apply lt_of_lt_of_le _ (lower_slope _ _)
    rw [heq,mul_comm a]
    exact mul_lt_mul_of_pos_left h' (sub_pos.mpr hhx)
  have hh : ∀ᶠ x in 𝓝 (best ε), Erasure.slope x < b := hc.continuousAt.eventually (Iio_mem_nhds hb')
  obtain ⟨x,⟨h,h'⟩,hlt⟩ := (((hm.and hh).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (best ε)))).and self_mem_nhdsWithin).exists
  obtain ⟨⟨hxl,hxu⟩,heq⟩ := open_range h
  have hhx : ε < rate x := hb ▸ rate_up hx ⟨tie_high.1.trans h.1.le,h.2.le⟩ hlt
  apply secant_right_simple he (show rate x ∈ Probability from
    ⟨by linarith [rate_bracket.1],hxu.le⟩) hhx
  apply lt_of_le_of_lt (upper_slope _ _) _
  rw [heq,mul_comm b]
  exact mul_lt_mul_of_pos_left h' (sub_pos.mpr hhx)

theorem full_loss_simple (h : (1:ℝ) ∈ Probability) (n : ℕ) (hn : 0 < n) :
    bitError_simple bits36 checks h n = (1:ℝ)/2 := by
  let s : Mask n 2 := fun _ => true
  let x : Words n 2 := fun _ _ => true
  have he : eraseMask h n 2 = atom s := by
    refine Selection.Dist.ext fun z => ?_
    rw [eraseMask,joint_apply,atom_apply]
    by_cases hz : s = z
    · simp [← hz,s]
    rw [ite_eq_right hz]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    apply prod_eq_zero (mem_univ i)
    rcases hu : z i with _|_
    · simp
    exact (hi hu.symm).elim
  have hh (σ : Matching n 6) : x ∈ hidden bits36 checks σ s := by
    refine mem_hidden.mpr ⟨?_,fun _ h => by contradiction⟩
    rw [solutions,mem_filter]
    refine ⟨mem_univ _,fun _ i => ?_⟩
    change (∏ _j ∈ atCheck checks i, (-1:ℝ)) = 1
    rw [prod_const,show (atCheck checks i).card = 6 from six _]; norm_num
  have ht (σ : Matching n 6) (j : Fin n × Fin 2) : freeBit bits36 checks σ s j :=
    ⟨x,hh σ,rfl⟩
  simp only [bitError_simple,lawMean,he,Selection.Dist.atom_E,freeCount,ht,ite_true,
    sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,
    Selection.Dist.const,Nat.cast_mul]
  field_simp

theorem bits_above_simple {ε : ℝ} (h : ε ∈ Probability) (he : threshold < ε) :
    Tendsto (bitError_simple bits36 checks h) atTop (𝓝 (ε * Erasure.response (best ε)^3 / 2)) := by
  rcases h.2.eq_or_lt with ht|ht
  · subst ε
    have hu := largest_root h he
    have hf : best 1 = 1 := le_antisymm (best_mem _).2 (hu.2
      (show (1:ℝ) ∈ {x ∈ Probability | x = 1 * Erasure.response x ^ 2} by norm_num [Probability,Erasure.response]))
    rw [hf]
    norm_num [Erasure.response]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (full_loss_simple h n hn).symm
  rw [funext (bayes_simple bits36 checks h)]
  exact ((extrinsic_positive_simple h he ht).const_mul ε).div_const 2


theorem below_tie (h : ε ∈ Probability) (he : ε < threshold) :
    Tendsto (bitError_simple bits36 checks h) atTop (𝓝 0) := by
  rw [funext (bayes_simple bits36 checks h)]
  simpa using ((extrinsic_zero_simple h he).const_mul ε).div_const 2
end Codes.Simple
