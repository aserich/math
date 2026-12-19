module

public import OddSpin.SplitIntegral

@[expose] public section
open MeasureTheory Filter Set
namespace OddSpin.Replica
noncomputable section

/-!
# Disintegration of the pair response

In the four-path term the formula below for the Gaussian moment is used
only where t₁₂ > m. We allow an arbitrary bounded extension off that set.
-/

def upper (m : ℝ) (v : ℝ → ℝ) (t : ℝ) := if m < t then v t else 0

@[fun_prop] lemma upper_meas {m : ℝ} {v : ℝ → ℝ} (hv : Measurable v) : Measurable (upper m v) :=
  hv.ite (measurableSet_lt measurable_const measurable_id) measurable_const

lemma upper_abs (m t : ℝ) (v : ℝ → ℝ) : |upper m v t| ≤ |v t| := by
  unfold upper; split <;> simp

def ref3 (m Q : ℝ) (x : Tr) := if m < x.2.1 then Q else 0

def ref4 (m Q T : ℝ) (x : Qu) :=
  if m < x.2 then (if m < x.1.2.1 then T else Q^2) else 0

@[fun_prop] lemma ref3_meas {m Q : ℝ} : Measurable (ref3 m Q) :=
  measurable_const.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
@[fun_prop] lemma ref4_meas {m Q T : ℝ} : Measurable (ref4 m Q T) :=
  (measurable_const.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const).ite
    (measurableSet_lt measurable_const measurable_snd) measurable_const

lemma ref3_bdd {m Q : ℝ} (hQ : |Q| ≤ 1) (x : Tr) : |ref3 m Q x| ≤ 1 := by
  unfold ref3; split <;> simp_all

lemma ref4_bdd {m Q T : ℝ} (hQ : |Q| ≤ 1) (hT : |T| ≤ 1) (x : Qu) :
    |ref4 m Q T x| ≤ 1 := by
  unfold ref4
  split
  · split
    · exact hT
    · exact abs_pow_le hQ 2
  · simp

lemma third_mul (m t c : ℝ) (g : ℝ → ℝ → ℝ) :
    third m t (fun s z => c*g s z) = c * third m t g := by
  simp only [third,intervalIntegral.integral_const_mul]; ring

lemma fourth_mul (s z c : ℝ) (g : ℝ → ℝ) :
    fourth s z (fun r => c*g r) = c*fourth s z g := by
  simp only [fourth,intervalIntegral.integral_const_mul]; ring

lemma cond4_eq (f : Qu → ℝ) (t s z : ℝ) :
    cond4 f (t,s,z) = fourth s z (fun r => f ((t,s,z),r)) := by
  rw [fourth,intervalIntegral.integral_of_le zero_le_one]
  rfl

variable {m Q T C D : ℝ} {u v : ℝ → ℝ}

lemma avg3_upper {f : Tr → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ C)
    (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hzero : ∀ t ≤ m, ∀ s z, f (t,s,z) = 0) :
    (∫ x, f x ∂μ₃) = ∫ t in m..1, third m t (fun s z => f (t,s,z)) := by
  rw [avg3 hf hb,← one_mul (∫ t in m..1, third m t (fun s z => f (t,s,z))),
    ← weighted_tail hm hm' 1,intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume)
    (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with t ht
  by_cases h : m < t
  · rw [ite_eq_left h,one_mul,cond3_eq hf hb hm ⟨h,ht.2⟩]
  · simp only [cond3, lineA,lineB,hzero t (le_of_not_gt h),integral_zero,add_zero,
        zero_div,ite_eq_right h]

theorem eval3_upper (hm : 0 ≤ m) (hm' : m ≤ 1) (hQ : |Q| ≤ 1)
    (hu : Measurable u) (hv : Measurable v) (bu : ∀ t, |u t| ≤ C) (bv : ∀ t, |v t| ≤ D) :
    law3.eval (ref3 m Q) (upper m u) v =
      ∫ t in m..1, u t * triple m t Q v := by
  let f := fun x : Tr => ref3 m Q x * upper m u x.1 * v x.2.2
  have hf : Measurable f := by unfold f; fun_prop
  have hb (x : Tr) : |f x| ≤ 1*C*D := by
    unfold f
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (ref3_bdd hQ x) ((upper_abs _ _ _).trans (bu _))
      (abs_nonneg _) zero_le_one) (bv _) (abs_nonneg _) (by simpa using (abs_nonneg _).trans (bu 0))
  have hz (t) (ht : t ≤ m) (s z) : f (t,s,z) = 0 := by simp [f,upper,not_lt.mpr ht]
  change (∫ x, f x ∂μ₃) = _
  rw [avg3_upper hf hb hm hm' hz]
  refine io_eq hm' fun t ht => ?_
  unfold triple
  rw [← third_mul]
  congr 1
  ext s z
  simp only [f,ref3,upper,ht.1,ite_true]
  split <;> ring

theorem eval4_upper (hm : 0 ≤ m) (hm' : m ≤ 1) (hQ : |Q| ≤ 1) (hT : |T| ≤ 1)
    (hu : Measurable u) (hv : Measurable v) (bu : ∀ t, |u t| ≤ C) (bv : ∀ t, |v t| ≤ D) :
    law4.eval (ref4 m Q T) (upper m u) v =
      ∫ t in m..1, u t * quad m t Q T v := by
  let f := fun x : Qu => ref4 m Q T x * upper m u x.1.1 * v x.2
  have hf : Measurable f := by unfold f; fun_prop
  have hb (x : Qu) : |f x| ≤ 1*C*D := by
    unfold f
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (ref4_bdd hQ hT x) ((upper_abs _ _ _).trans (bu _))
      (abs_nonneg _) zero_le_one) (bv _) (abs_nonneg _) (by simpa using (abs_nonneg _).trans (bu 0))
  have hz (t) (ht : t ≤ m) (s z) : cond4 f (t,s,z) = 0 := by
    simp [cond4,f,upper,not_lt.mpr ht,atomA,atomB]
  change (∫ x, f x ∂μ₄) = _
  rw [avg4 hf hb,avg3_upper (cond4_meas hf) (cond4_bdd hb) hm hm' hz]
  refine io_eq hm' fun t ht => ?_
  unfold quad
  rw [← third_mul]
  congr 1
  ext s z
  rw [cond4_eq,← fourth_mul]
  congr 1
  ext r
  simp only [f,ref4,upper,ht.1,ite_true]
  split <;> ring

end
end OddSpin.Replica
