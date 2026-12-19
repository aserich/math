module
public import OddSpin.AddOne

@[expose] public section
open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
namespace OddSpin.Join
noncomputable section
variable {F G : Counts → ℝ} {B : ℝ} {r s : Rates} {d e : ℝ≥0} {p : Counts}


/-! # The two-jump remainder is uniform over the background -/
lemma rate_error {s : ℝ} (h : 0≤s) : s-Real.exp (-s)*s ≤ s^2 := by
  nlinarith [Real.add_one_le_exp (-s)]

lemma Lips.isolate (hf : Lips B F) (p : Counts) (r : Rates) (hp : size p = 1) :
    |pressure F r - F 0 - ((r.1:ℝ)+r.2)*jump p F 0| ≤
      2*B*(((r.1:ℝ)+r.2)-(law r).real {p}) := by
  let z : Counts → ℝ := Set.indicator {p} 1
  have hi : Integrable z (law r) := (integrable_const (1:ℝ)).indicator (measurableSet_singleton p)
  have he : (∫ n, z n ∂law r) = (law r).real {p} := integral_indicator_one (measurableSet_singleton p)
  let w := fun n => F n - F 0 - size n * jump p F 0
  have hiw : Integrable w (law r) :=
    ((hf.int₀ r).sub (integrable_const (F 0))).sub ((size_integrable r).mul_const _)
  have hw : ∀ n, ‖w n‖ ≤ 2*B*(size n - z n) := by
    intro n
    by_cases hn : n = p
    · simp [hn,hp,w,jump,z]
    have hz : z n = 0 := by simp [z,hn]
    have h₁ := hf 0 n
    have h₂ := hf.jump_bound hp 0
    simp only [zero_add] at h₁
    rw [Real.norm_eq_abs,hz,sub_zero]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (show 0 ≤ size n by unfold size; positivity)]
    linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ size n by unfold size; positivity)]
  have eq : ∫ n, w n ∂law r = pressure F r - F 0 - ((r.1:ℝ)+r.2)*jump p F 0 := by
    unfold w
    rw [integral_sub (f:=fun n => F n-F 0) ((hf.int₀ r).sub (integrable_const _))
      ((size_integrable r).mul_const _),integral_mul_const,size_mean,
      integral_sub (hf.int₀ r) (integrable_const _)]
    simp [pressure]
  rw [←eq,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono hiw.norm (((size_integrable r).sub hi).const_mul _) hw).trans ?_
  rw [integral_const_mul,integral_sub' (size_integrable r) hi,size_mean,he]

lemma jump_shift (h : Lips B F) (r : Rates) (p : Counts) :
    jump p (shift r F) 0 = pressure (jump p F) r := by
  unfold jump shift pressure
  simp only [zero_add]
  simp_rw [add_comm p]
  have hh := h.int r p
  simp_rw [add_comm p] at hh
  rw [integral_sub hh (h.int₀ r)]

lemma Lips.single (h : Lips B F) (r s : Rates) (hp : size p = 1)
    (hs : (law s).real {p} = Real.exp (-((s.1:ℝ)+s.2))*((s.1:ℝ)+s.2)) :
    |pressure F (r+s) - pressure F r - ((s.1:ℝ)+s.2)*pressure (jump p F) r| ≤
      2*B*((s.1:ℝ)+s.2)^2 := by
  have hr := (h.shifted r).isolate p s hp
  have hz : shift r F 0 = pressure F r := by simp [shift,pressure]
  rw [jump_shift h, hz, hs] at hr
  rw [add_comm, csum h]
  exact hr.trans (mul_le_mul_of_nonneg_left (rate_error (by positivity))
    (mul_nonneg (by norm_num) h.pos))

lemma Lips.one_left (h : Lips B F) (r : Rates) (d : ℝ≥0) :
    |pressure F (r+(d,0))-pressure F r - d*pressure (jump left F) r| ≤ 2*B*(d:ℝ)^2 := by
  simpa using h.single r (d,0) (p:=left) (by simp [size,left]) (by simp [unit_mass_left])

lemma Lips.one_right (h : Lips B F) (r : Rates) (d : ℝ≥0) :
    |pressure F (r+(0,d))-pressure F r - d*pressure (jump right F) r| ≤ 2*B*(d:ℝ)^2 := by
  simpa using h.single r (0,d) (p:=right) (by simp [size,right]) (by simp [unit_mass_right])

def cutRate (d e : ℝ≥0) (t : ℝ) : Rates :=
  (d * (1-t).toNNReal,e*t.toNNReal)

def drift (d e : ℝ≥0) (F : Counts → ℝ) (t : ℝ) :=
  (e:ℝ) * pressure (jump right F) (cutRate d e t) -
    (d:ℝ) * pressure (jump left F) (cutRate d e t)

variable {s t : ℝ}
lemma cut_left (d e : ℝ≥0) (h : s ≤ t) (ht : t ≤ 1) :
    (d*(1-t).toNNReal,e*s.toNNReal) + (d*(t-s).toNNReal,0) = cutRate d e s := by
  ext <;> simp [cutRate,Real.coe_toNNReal _ (sub_nonneg.mpr h),
    Real.coe_toNNReal _ (sub_nonneg.mpr ht),Real.coe_toNNReal _ (sub_nonneg.mpr (h.trans ht))]
  ring

lemma cut_right (d e : ℝ≥0) (h : s ≤ t) (hs : 0 ≤ s) :
    (d*(1-t).toNNReal,e*s.toNNReal) + (0,e*(t-s).toNNReal) = cutRate d e t := by
  ext <;> simp [cutRate,Real.coe_toNNReal _ (sub_nonneg.mpr h),
    Real.coe_toNNReal _ hs,Real.coe_toNNReal _ (hs.trans h)]
  ring


end
end OddSpin.Join
