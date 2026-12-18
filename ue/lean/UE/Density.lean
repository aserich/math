module
public import UE.RoofBound

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {n m k : ℕ} {a b c t p s ε δ : ℝ}

def atRate (a : ℝ) (n : ℕ) := ⌊a * n⌋₊

def HasRate (M : ℕ → ℕ) (a : ℝ) :=
  Tendsto (fun n => (M n:ℝ) / n) atTop (𝓝 a)

theorem atRate_le (ha : 0 ≤ a) (n : ℕ) : (atRate a n:ℝ) ≤ a*n :=
  Nat.floor_le (by positivity)

theorem atRate_ge (a : ℝ) (n : ℕ) : a*n-1 ≤ (atRate a n:ℝ) :=
  (sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)).le

theorem size_top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

theorem atRate_law (ha : 0 ≤ a) : HasRate (atRate a) a := by
  have hh : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop size_top
  have hl : Tendsto (fun n : ℕ => a - 1/(n:ℝ)) atTop (𝓝 a) :=
    by simpa using (tendsto_const_nhds (x := a)).sub hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)),sub_mul,div_mul_cancel₀ _ (by positivity)]
    exact atRate_ge a n
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  exact atRate_le ha _

theorem atRate_top (ha : 0 < a) : Tendsto (atRate a) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [(size_top.const_mul_atTop ha).eventually (eventually_ge_atTop ((k:ℝ)+1))]
    with n hn
  have he : (k:ℝ) ≤ atRate a n := by linarith only [hn,atRate_ge a n]
  exact_mod_cast he

theorem HasRate.lower {M : ℕ → ℕ} (h : HasRate M a) (hb : b < a) :
    ∀ᶠ n in atTop, b*n ≤ (M n:ℝ) := by
  unfold HasRate at h
  filter_upwards [h.eventually (lt_mem_nhds hb),eventually_gt_atTop 0] with n hn hn'
  exact ((lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hn).le

theorem HasRate.upper {M : ℕ → ℕ} (h : HasRate M a) (hb : a < b) :
    ∀ᶠ n in atTop, (M n:ℝ) ≤ b*n := by
  unfold HasRate at h
  filter_upwards [h.eventually (gt_mem_nhds hb),eventually_gt_atTop 0] with n hn hn'
  exact ((div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hn).le

theorem sqrt_ratio (a : ℝ) :
    Tendsto (fun n : ℕ => √(a*n)/(n:ℝ)) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := √a)).div_atTop (tendsto_sqrt_atTop.comp size_top)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  change √a / √(n:ℝ) = _
  rw [Real.sqrt_mul' _ (by positivity)]
  have hh : 0 < √(n:ℝ) := by positivity
  field_simp
  rw [he]

theorem ratio_of_ratios (x y : ℕ → ℝ)
    (hx : Tendsto (fun n => x n / (n:ℝ)) atTop (𝓝 a))
    (hy : Tendsto (fun n => y n / (n:ℝ)) atTop (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun n => x n / y n) atTop (𝓝 (a/b)) := by
  apply (hx.div hy hb).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change x n / (n:ℝ) / (y n / n) = _
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  rw [← mul_assoc,mul_assoc (x n) _ (n:ℝ),inv_mul_cancel₀ (by positivity),mul_one]

end
end UE

