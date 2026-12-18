module
public import Selection.ProductVariance

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

def clipLog (B x : ℝ) := log (max (min x B) B⁻¹)

variable {B a b x y : ℝ}

theorem clipLog_bt (hB : 1 ≤ B) : BTest (clipLog B) := by
  have hp := zero_lt_one.trans_le hB
  have hl : B⁻¹ ≤ B := (inv_le_one_of_one_le₀ hB).trans hB
  refine ⟨((continuous_id.min continuous_const).max continuous_const).log
    (fun x => (lt_of_lt_of_le (inv_pos.mpr hp) (le_max_right (min x B) _)).ne'),
    log B,log_nonneg hB,fun x => ?_⟩
  have hh : B⁻¹ ≤ max (min x B) B⁻¹ := le_max_right _ _
  apply abs_le.mpr
  rw [← log_inv]
  exact ⟨log_le_log (inv_pos.mpr hp) hh,log_le_log ((inv_pos.mpr hp).trans_le hh)
    (max_le (min_le_right _ _) hl)⟩

theorem clipLog_formula (hB : 1 ≤ B) (hx : 0 < x) :
    clipLog B x = max (min (log x) (log B)) (log B⁻¹) := by
  have hp := zero_lt_one.trans_le hB
  have hl : B⁻¹ ≤ B := (inv_le_one_of_one_le₀ hB).trans hB
  unfold clipLog
  rcases _root_.le_total x B with h|h
  · rw [min_eq_left h,min_eq_left (log_le_log hx h)]
    rcases _root_.le_total x B⁻¹ with h'|h'
    · rw [max_eq_right h',max_eq_right (log_le_log hx h')]
    rw [max_eq_left h',max_eq_left (log_le_log (inv_pos.mpr hp) h')]
  rw [min_eq_right h,min_eq_right (log_le_log hp h),max_eq_left hl,
    max_eq_left (log_le_log (inv_pos.mpr hp) hl)]

def logJump (a b : ℝ) := |log a| + |log b|

theorem logJump_nn (a b : ℝ) : 0 ≤ logJump a b := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem clipLog_jump (hB : 1 ≤ B) (ha : 0 < a) (hb : 1 ≤ b) (hx : 0 ≤ x)
    (hy : a*x ≤ y) (hy' : y ≤ b*x) : |clipLog B y - clipLog B x| ≤ logJump a b := by
  rcases hx.eq_or_lt with he|hx
  · have h : y = x := by rw [← he] at hy hy' ⊢; linarith
    rw [h,sub_self,abs_zero]
    exact logJump_nn _ _
  have hax := mul_pos ha hx
  have hp := hax.trans_le hy
  rw [clipLog_formula hB hp,clipLog_formula hB hx]
  refine (abs_max_sub_max_le_abs _ _ _).trans
    ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg _)]
  have h1 := log_le_log hax hy
  have h2 := log_le_log hp hy'
  rw [log_mul ha.ne' hx.ne'] at h1
  rw [log_mul (zero_lt_one.trans_le hb).ne' hx.ne'] at h2
  unfold logJump
  exact abs_le.mpr ⟨by linarith [neg_le_abs (log a),abs_nonneg (log b)],
    by linarith [le_abs_self (log b),abs_nonneg (log a)]⟩

theorem clipLog_error (hB : 1 ≤ B) (hx : 0 ≤ x) :
    |x * log x - x * clipLog B x| ≤ B⁻¹ * (1 + x^2) := by
  have hp := zero_lt_one.trans_le hB
  have hl : B⁻¹ ≤ B := (inv_le_one_of_one_le₀ hB).trans hB
  rcases hx.eq_or_lt with he|hx
  · simp [← he,hp.le]
  unfold clipLog
  rw [← mul_sub,abs_mul,abs_of_pos hx]
  rcases _root_.le_total x B with h|h
  · rw [min_eq_left h]
    rcases _root_.le_total x B⁻¹ with h'|h'
    · rw [max_eq_right h',abs_of_nonpos (sub_nonpos.mpr (log_le_log hx h')),neg_sub,
        ← log_div (inv_pos.mpr hp).ne' hx.ne']
      refine (mul_le_mul_of_nonneg_left (log_le_self (by positivity)) hx.le).trans ?_
      rw [mul_div_cancel₀ _ hx.ne']
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
    rw [max_eq_left h',sub_self,abs_zero,mul_zero]
    positivity
  rw [min_eq_right h,max_eq_left hl,abs_of_nonneg (sub_nonneg.mpr (log_le_log hp h)),
    ← log_div hx.ne' hp.ne']
  refine (mul_le_mul_of_nonneg_left (log_le_self (by positivity)) hx.le).trans ?_
  rw [div_eq_mul_inv]
  nlinarith [inv_pos.mpr hp]

variable {S : Type} [Fintype S]
theorem clip_insertion (p : Dist S) (hB : 1 ≤ B) (ha : 0 < a) (hb : 1 ≤ b) :
    Insertion (fun u => clipLog B (p.E u)) a b (logJump a b) := by
  intro u hu v hv
  refine clipLog_jump hB ha hb (p.nonneg hu) ?_ ?_
  · rw [← p.left]
    exact p.mono fun i => by
      rw [Pi.mul_apply,mul_comm (u i)]
      exact mul_le_mul_of_nonneg_right (hv i).1 (hu i)
  rw [← p.left]
  exact p.mono fun i => by
    rw [Pi.mul_apply,mul_comm (u i)]
    exact mul_le_mul_of_nonneg_right (hv i).2 (hu i)

end
end Selection

