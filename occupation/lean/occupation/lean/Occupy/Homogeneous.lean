module
public import Occupy.Threshold

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}

@[simp] theorem total_zero_left (x : ℝ) : total 0 x = 0 := by simp [total]
@[simp] theorem total_zero_right (x : ℝ) : total x 0 = 0 := by simp [total]

theorem total_scale (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    total (c*x) (c*y) = c * total x y := by
  rcases hc.eq_or_lt with rfl|hc
  · simp
  rcases hx.eq_or_lt with rfl|hx
  · simp
  rcases hy.eq_or_lt with rfl|hy
  · simp
  rw [total,total,← mul_add,log_mul hc.ne' (add_pos hx hy).ne',log_mul hc.ne' hx.ne',
    log_mul hc.ne' hy.ne']
  ring

theorem critical_eq (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s) :
    critical r s * (total r s - log ((r+s).choose r)) = total r s := by
  obtain ⟨hl,hu,he⟩ := rate hr hs hk
  rw [critical,he,← one_sub_mul,← mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr hu).ne',one_mul]

theorem of_log_ratio (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (h : (d:ℝ)*log n = (m:ℝ)*total a b) :
    n^d * (a^a * b^b)^m = ((a+b)^(a+b))^m := by
  have he : (((n^d * (a^a*b^b)^m:ℕ):ℝ)) = (((((a+b)^(a+b))^m):ℕ):ℝ) := by
    apply log_injOn_pos (by change 0 < _; positivity) (by change 0 < _; positivity)
    push_cast
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow,
      log_mul (by positivity) (by positivity),log_pow,log_pow]
    rw [Nat.cast_add]
    unfold total at h
    linarith only [h]
  exact Nat.cast_inj.mp he

theorem ratio_coprime (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (cop : a.Coprime b)
    (h : n^d * (a^a * b^b)^m = ((a+b)^(a+b))^m) : a = 1 ∧ b = 1 := by
  have hd : a^a * b^b ∣ ((a+b)^(a+b))^m := by
    rw [← h]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ hm.ne') _
  have ca := ((Nat.coprime_self_add_right.mpr cop).pow_right (a+b)).pow_right m
  have cb := ((Nat.coprime_add_self_right.mpr cop.symm).pow_right (a+b)).pow_right m
  exact ⟨ca.eq_one_of_dvd ((dvd_pow_self a ha.ne').trans ((dvd_mul_right _ _).trans hd)),
    cb.eq_one_of_dvd ((dvd_pow_self b hb.ne').trans ((dvd_mul_left _ _).trans hd))⟩
end
end Occupy
