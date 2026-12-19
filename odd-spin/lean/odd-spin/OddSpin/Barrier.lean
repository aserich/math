module

public import OddSpin.Crossing

@[expose] public section
open MeasureTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-!
# The strict support barrier

We use the coordinate y with t = c y^k, k = p - 1. This avoids
differentiating a fractional power at the origin. At an interior
stationary point the value of the barrier is exactly the area test.
-/

def total (m : Coeff) (v t : ℝ) := ∫ z in (0:ℝ)..t, gamma m v z
def testA (k : ℕ) (m : Coeff) (v t : ℝ) :=
  total m v t - (k:ℝ)/(k+1)*t*gamma m v t
def testN (k : ℕ) (m : Coeff) (v t : ℝ) :=
  gamma m v t - (k:ℝ)*t*curvature m v t
def wall (k : ℕ) (c : ℝ) (m : Coeff) (v y : ℝ) :=
  total m v (c*y^k) - (k:ℝ)/(k+1)*c*y^(k+1)
def frac (k : ℕ) (c : ℝ) (m : Coeff) (v y : ℝ) :=
  gamma m v (c*y^k) / y

section
variable {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] {m : Y → Coeff} {v t : Y → ℝ}

lemma total_cont (hm : Continuous m) (hv : Continuous v) (ht : Continuous t) :
    Continuous (fun y => total (m y) (v y) (t y)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun y => gamma (m y) (v y))
    (continuous_gamma (hm.comp continuous_fst) (hv.comp continuous_fst) continuous_snd) ht

lemma testA_cont (k : ℕ) (hm : Continuous m) (hv : Continuous v) (ht : Continuous t) :
    Continuous (fun y => testA k (m y) (v y) (t y)) :=
  (total_cont hm hv ht).sub ((continuous_const.mul ht).mul (continuous_gamma hm hv ht))

lemma testN_cont (k : ℕ) (hm : Continuous m) (hv : Continuous v) (ht : Continuous t) :
    Continuous (fun y => testN k (m y) (v y) (t y)) :=
  (continuous_gamma hm hv ht).sub ((continuous_const.mul ht).mul (continuous_curvature hm hv ht))

end

variable {k : ℕ} {c v t y : ℝ} (m : Coeff)

lemma rs_testA (k : ℕ) (hv : 0 ≤ v) (ht : 0 ≤ t) :
    testA k full v t = area k t := by
  rw [testA,total,area,rs_gamma hv ht,eq_integral (g:=Q) ht (fun _ h => rs_gamma hv h.1.le)]

lemma rs_testN (k : ℕ) (hv : 0 ≤ v) (ht : 0 ≤ t) :
    testN k full v t = num k t := by rw [testN,num,rs_gamma hv ht,rs_curv hv ht]

lemma wall_cont (k : ℕ) (c v : ℝ) : Continuous (wall k c m v) :=
  (total_cont continuous_const continuous_const (continuous_const.mul (continuous_id.pow _))).sub
    (continuous_const.mul (continuous_id.pow _))

lemma wall_stationary (h : gamma m v (c*y^k) = y) :
    wall k c m v y = testA k m v (c*y^k) := by
  rw [wall,testA,h,pow_succ]
  ring

lemma wall_deriv (k : ℕ) (c v y : ℝ) :
    HasDerivAt (wall k c m v)
      (c*k*y^(k-1)*(gamma m v (c*y^k) - y)) y := by
  have h := (continuous_primitive (gamma_cont m v) 0 (c*y^k)).comp y
    (((hasDerivAt_id' y).pow k).const_mul c)
  convert h.sub (((hasDerivAt_id' y).pow (k+1)).const_mul ((k:ℝ)/(k+1)*c)) using 1
  · rfl
  rcases k with _|k
  · simp
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one]
  field_simp
  ring

lemma frac_deriv (hk : 0 < k) (hc : 0 < c) (hv : 0 ≤ v) (hy : 0 < y) :
    HasDerivAt (frac k c m v) (-testN k m v (c*y^k)/y^2) y := by
  have h := (gamma_deriv m hv (show 0 < c*y^k by positivity)).comp y
    (((hasDerivAt_id' y).pow k).const_mul c)
  convert h.div (hasDerivAt_id' y) hy.ne' using 1
  · rfl
  unfold testN
  simp only [Function.comp_apply,Pi.pow_apply,mul_one]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.succ_sub_one,pow_succ]
  ring

lemma frac_falls (hk : 0 < k) (hc : 0 < c) (hv : 0 ≤ v) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : ∀ t ∈ Icc (c*a^k) (c*b^k), 0 < testN k m v t) :
    frac k c m v b < frac k c m v a := by
  have hd (y : ℝ) (h : y ∈ Icc a b) := frac_deriv m hk hc hv (ha.trans_le h.1)
  apply fall hab (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (g:=fun y => -testN k m v (c*y^k)/y^2) (fun x hx => hd x (Ioo_subset_Icc_self hx))
  intro y hy
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (hp _ ⟨mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ha.le hy.1.le _) hc.le,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (ha.trans hy.1).le hy.2.le _) hc.le⟩)) (sq_pos_of_pos (ha.trans hy.1))

lemma interior_peak {f : ℝ → ℝ} {q : ℝ} (hf : Continuous f) (hz : f 0 = 0) (hq : f q = 0)
    (hy : y ∈ Ioo (0:ℝ) q) (h : 0 ≤ f y) :
    ∃ x ∈ Ioo (0:ℝ) q, 0 ≤ f x ∧ IsLocalMax f x := by
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨y,Ioo_subset_Icc_self hy⟩ hf.continuousOn
  have h₁ := hmax (Ioo_subset_Icc_self hy)
  by_cases hx' : 0 < f x
  · have h₂ : x ∈ Ioo (0:ℝ) q := ⟨hx.1.lt_of_ne (by rintro rfl; linarith),
      hx.2.lt_of_ne (by rintro rfl; linarith)⟩
    exact ⟨x,h₂,hx'.le,hmax.isLocalMax (Icc_mem_nhds h₂.1 h₂.2)⟩
  refine ⟨y,hy,h,?_⟩
  have h₂ : IsMaxOn f (Icc 0 q) y := fun t ht => (hmax ht).trans ((not_lt.mp hx').trans h)
  exact h₂.isLocalMax (Icc_mem_nhds hy.1 hy.2)

end
end OddSpin.Heat
