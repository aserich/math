module

public import OddSpin.FourStates

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open OddSpin.Join

namespace OddSpin.Cross
noncomputable section

theorem sqrt_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x+y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

theorem pow_sqrt {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx' : x ≤ u^2) (hy' : y ≤ v^2)
    (m : Counts) : Real.sqrt (power x y m) ≤ power u v m := by
  rw [Real.sqrt_le_iff]
  unfold power
  rw [mul_pow,pow_right_comm u, pow_right_comm v]
  exact ⟨by positivity, mul_le_mul (pow_le_pow_left₀ hx hx' _) (pow_le_pow_left₀ hy hy' _)
    (by positivity) (by positivity)⟩

theorem pair_sqrt (m : Counts) :
    Real.sqrt (pair (9/5) (1/5) m) ≤ pair (27/20) (9/20) m := by
  unfold pair
  refine (sqrt_sub (power_pos (by norm_num) (by norm_num) _).le
    (power_pos (by norm_num) (by norm_num) _).le).trans (add_le_add ?_ ?_)
  · apply pow_sqrt <;> norm_num
  · apply pow_sqrt <;> norm_num

def upper (w : Sample) := allFour (27/20) (9/20) w / 2

theorem part_sqrt (w : Sample) : Real.sqrt (part w) ≤ upper w := by
  have hh : 0 < allFour (9/5) (1/5) w := by
    exact add_pos (pair_pos (by norm_num) (by norm_num) _)
      (pair_pos (by norm_num) (by norm_num) _)
  unfold part upper
  rw [Real.sqrt_div hh.le,show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (sqrt_sub (pair_pos (by norm_num) (by norm_num) _).le
    (pair_pos (by norm_num) (by norm_num) _).le).trans (add_le_add (pair_sqrt w.1) (pair_sqrt w.2))

theorem upper_mean : (∫ w, upper w ∂joint 6 6) = 2 * Real.exp (-6/5) := by
  unfold upper
  rw [integral_div,four_mean _ (by norm_num) (by norm_num)]
  norm_num; ring

theorem tangent {z m y : ℝ} (hz : 0 < z) (hm : 0 < m) (hy : Real.sqrt z ≤ y) :
    Real.log z ≤ 2 * (y / m - 1 + Real.log m) := by
  have h := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr hz) hm)
  rw [Real.log_div (Real.sqrt_pos.mpr hz).ne' hm.ne',Real.log_sqrt hz.le] at h
  linarith [div_le_div_of_nonneg_right hy hm.le]

theorem midpoint_bound : value 6 6 ≤ 2 * Real.log 2 - 12 / 5 := by
  let m := 2 * Real.exp (-6/5)
  have hm : 0 < m := by unfold m; positivity
  have hi : Integrable upper (joint 6 6) :=
    (four_int 6 6 (by norm_num : 0 ≤ (27:ℝ)/20) (by norm_num : 0 ≤ (9:ℝ)/20)).div_const _
  have hu : Integrable (fun w => upper w / m - 1 + Real.log m) (joint 6 6) :=
    ((hi.div_const m).sub (integrable_const 1)).add (integrable_const _)
  have h := integral_mono (log_part_int 6 6) (hu.const_mul 2)
    (fun w => tangent (part_pos w) hm (part_sqrt w))
  have hv : Integrable (fun w => upper w / m - 1) (joint 6 6) :=
    (hi.div_const m).sub (integrable_const _)
  rw [integral_const_mul,
    integral_add hv (integrable_const _),
    integral_sub (hi.div_const m) (integrable_const 1),integral_div,
    upper_mean,show 2 * Real.exp (-6/5) / m = 1 from div_self hm.ne',
    integral_const,integral_const] at h
  simp only [probReal_univ,one_smul,sub_self,zero_add,m,Real.log_mul (by norm_num : (2:ℝ) ≠ 0)
    (Real.exp_pos _).ne',Real.log_exp] at h
  unfold value
  linarith

theorem log_two : Real.log 2 < 7/10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 7/10) 4)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem zero_count : ∀ᵐ n ∂law (0,0), n = (0,0) := by
  have hn : 0 ≤ size := fun n => by change 0 ≤ size n; unfold size; positivity
  have hi : ∫ n, size n ∂law (0,0) = 0 := by rw [size_mean];norm_num
  have h := (integral_eq_zero_iff_of_nonneg hn (size_integrable _)).mp hi
  filter_upwards [h] with n he
  change size n = 0 at he
  have hz : (n.1:ℝ) = 0 ∧ (n.2:ℝ) = 0 := by
    unfold size at he
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n.1,Nat.cast_nonneg (α := ℝ) n.2]
  ext <;> simp_all

theorem endpoint_bound (a b : ℝ≥0) (h : a = 0 ∨ b = 0) : -Real.log 2 ≤ value a b := by
  have hz : ∀ᵐ w ∂joint a b, w.1 = (0,0) ∨ w.2 = (0,0) := by
    rcases h with rfl|rfl
    · have h' := (Measure.quasiMeasurePreserving_fst (μ := law (0,0)) (ν := law (b,b))).ae zero_count
      exact h'.mono fun _ e => .inl e
    · have h' := (Measure.quasiMeasurePreserving_snd (μ := law (a,a)) (ν := law (0,0))).ae zero_count
      exact h'.mono fun _ e => .inr e
  have hb : (fun _ : Sample => -Real.log 2) ≤ᵐ[joint a b] fun w => Real.log (part w) := by
    filter_upwards [hz] with w hw
    rw [← Real.log_inv]
    apply Real.log_le_log (by norm_num)
    have h1 := pair_pos (show (0:ℝ) < 9/5 by norm_num) (show (0:ℝ) < 1/5 by norm_num) w.1
    have h2 := pair_pos (show (0:ℝ) < 9/5 by norm_num) (show (0:ℝ) < 1/5 by norm_num) w.2
    have h0 : pair (9/5) (1/5) (0,0) = 2 := by norm_num [pair,power]
    unfold part allFour
    rcases hw with he|he <;> rw [he,h0] <;> linarith
  simpa [value] using integral_mono_ae (integrable_const _) (log_part_int a b) hb

/-- At d=24, a=4/5 the midpoint is strictly below both endpoints.
    Each pair of rates is for the two axes, with that rate for each sign. -/
theorem midpoint_failure : value 6 6 < (value 12 0 + value 0 12) / 2 := by
  linarith [endpoint_bound 12 0 (.inr rfl), endpoint_bound 0 12 (.inl rfl),
    midpoint_bound,log_two]

def pressure (t : ℝ) := value (12*(1-t).toNNReal) (12*t.toNNReal)

theorem nonconcave : ¬ ConcaveOn ℝ (Set.Icc (0:ℝ) 1) pressure := by
  intro h
  have hh := h.2 (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp)
      (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have he : pressure (1/2) = value 6 6 := by
    unfold pressure
    congr 1 <;> ext <;> rw [NNReal.coe_mul,Real.coe_toNNReal _ (by norm_num)] <;> norm_num
  norm_num [smul_eq_mul] at hh
  rw [he] at hh
  norm_num [pressure] at hh
  linarith [midpoint_failure]

end
end OddSpin.Cross

