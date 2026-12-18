module
public import Erasure.Exposure

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {n k d m : ℕ} {v : Fin k → Fin d} {w : Fin k → Fin m}
    {σ : Matching n k} {ε a b : ℝ} {x y : Words n d}
open scoped Classical
variable {s : Mask n d} {j : Fin n × Fin d}

theorem fail_bounded (v : Fin k → Fin d) (w : Fin k → Fin m)
    (σ : Matching n k) (s : Mask n d) : fail v w σ s ∈ Probability := by
  have hp := positive_card v w σ s
  have hh : (1:ℝ) ≤ (hidden v w σ s).card := by
    exact_mod_cast (show 1 ≤ (hidden v w σ s).card from
      Nat.one_le_of_lt (card_pos.mpr ⟨_,zero_mem _ _ _ _⟩))
  exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hh),sub_le_self _ (by positivity)⟩

theorem block_bounded (v : Fin k → Fin d) (w : Fin k → Fin m)
    (h : ε ∈ Probability) (n : ℕ) : blockError v w h n ∈ Probability :=
  Selection.Dist.bounds _ fun _ => Selection.Dist.bounds _ fun _ =>
    fail_bounded v w _ _

def slack := 8 / (log 2)^2

theorem null_sq {c : ℝ} (hc : 1 ≤ c) (a : ℝ) :
    a^2*(1 - (1-c⁻¹)) ≤ 2*(log c / log 2-a)^2+slack := by
  have hp : 0 < c := by linarith
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have he : log c = 2*log (√c) := by
    calc
      _ = log (√c ^ 2) := congrArg log (Real.sq_sqrt hp.le).symm
      _ = _ := by rw [Real.log_pow];norm_num
  have hs : log c ^ 2 ≤ 4*c := by
    have hu := log_le_sub_one_of_pos (sqrt_pos_of_pos hp)
    have ht := pow_le_pow_left₀ (log_nonneg hc) (show log c ≤ 2*√c by linarith) 2
    rw [mul_pow,Real.sq_sqrt hp.le] at ht
    linarith
  let u := log c/log 2
  have hm : 2*u^2 ≤ c*slack := by
    unfold u slack
    rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
    linarith
  rw [sub_sub_cancel,← div_eq_mul_inv,div_le_iff₀ hp]
  change a^2 ≤ (2*(u-a)^2+slack)*c
  linarith only [hm,sq_nonneg (a-2*u),mul_le_mul_of_nonneg_right hc (sq_nonneg (u-a))]

theorem estimate (v : Fin k → Fin d) (w : Fin k → Fin m)
    (h : ε ∈ Probability) (n : ℕ) :
    (mean k d n h (nullity v w))^2*(1-blockError v w h n) ≤ 2*n*(d+4*k)+slack := by
  let a := mean k d n h (nullity v w)
  let p := Selection.Dist.uniform (Matching n k)
  let r := eraseMask h n d
  have hu (σ : Matching n k) (s) :
      a^2*(1-fail v w σ s) ≤ 2*(nullity v w σ s-a)^2+slack := by
    exact null_sq (by exact_mod_cast (show 1 ≤ (hidden v w σ s).card from
      Nat.one_le_of_lt (card_pos.mpr ⟨_,zero_mem _ _ _ _⟩))) a
  have ht := p.mono fun σ => r.mono (hu σ)
  simp only [Selection.Dist.left,Selection.Dist.sub,Selection.Dist.const,
    Selection.Dist.add,Selection.Dist.square] at ht
  have hh := spread_bound v w h n
  change p.E (fun σ => r.E (fun s => nullity v w σ s^2)) - a^2 ≤ _ at hh
  change a^2*(1-p.E (fun σ => r.E (fail v w σ))) ≤ _
  change a^2*(1-p.E (fun σ => r.E (fail v w σ))) ≤ 2*
    (p.E (fun σ => r.E (fun s => nullity v w σ s^2))-2*a*a+a^2)+slack at ht
  linarith


/-- Positive limiting conditional entropy forces block success to vanish. -/
theorem strong_converse [NeZero d] (v : Fin k → Fin d) (w : Fin k → Fin m)
    (h : ε ∈ Probability) (hl : Tendsto (bySize v w h) atTop (𝓝 a)) (hp : 0 < a) :
    Tendsto (blockError v w h) atTop (𝓝 1) := by
  let C := (2*((d:ℝ)+4*k)+slack)/d^2
  have ht := tendsto_const_nhds (x := C) |>.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs : Tendsto (fun n => C/n / (bySize v w h n)^2) atTop (𝓝 0) := by
    have hh := ht.div (hl.pow 2) (pow_ne_zero _ hp.ne')
    rw [zero_div] at hh
    exact hh
  have hf : Tendsto (fun n => 1-blockError v w h n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => sub_nonneg.mpr (block_bounded _ _ _ _).2) ?_ hs
    filter_upwards [eventually_gt_atTop 0,hl.eventually (Ioi_mem_nhds hp)] with n hn hm
    have hu : 0 < bySize v w h n := hm
    have hh := estimate v w h n
    have hr : mean k d n h (nullity v w) ^ 2 * (1-blockError v w h n) ≤
        (2*((d:ℝ)+4*k)+slack)*n := by
      have h₀ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
      have h₁ : 0 ≤ slack := by unfold slack;positivity
      linarith [mul_le_mul_of_nonneg_right h₀ h₁]
    rw [le_div_iff₀ (by positivity : 0 < bySize v w h n ^ 2)]
    unfold C bySize
    field_simp
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  simpa only [sub_sub_cancel,sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hf

end
end OnePool.Erasure
