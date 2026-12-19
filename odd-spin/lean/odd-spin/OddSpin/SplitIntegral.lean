module

public import OddSpin.SplitLaw

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace OddSpin.Replica
noncomputable section

/-! Integration by conditioning on the old splits. -/

variable {Ω : Type*} [MeasurableSpace Ω] {C : ℝ}

lemma bounded {ν : Measure Ω} [IsFiniteMeasure ν] {g : Ω → ℝ}
    (h : Measurable g) (hb : ∀ x, |g x| ≤ C) : Integrable g ν :=
  Integrable.of_bound h.aestronglyMeasurable C
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb x))

lemma avg_bdd {ν : Measure Ω} [IsProbabilityMeasure ν] {g : Ω → ℝ}
    (hb : ∀ x, |g x| ≤ C) : |∫ x, g x ∂ν| ≤ C := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C) ?_).trans (by simp)
  exact Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb x)

lemma interval_bdd {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ t, |f t| ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  unfold uIoc
  exact bounded hf hb

def cond3 (f : Tr → ℝ) (t : ℝ) :=
  ((∫ r, f (lineA (t,r)) ∂unit) + ∫ r, f (lineB (t,r)) ∂unit)/2

def cond4 (f : Qu → ℝ) (p : Tr) :=
  ((∫ r, f (p,r) ∂unit) + f (atomA p) + f (atomB p))/3

@[fun_prop] lemma cond4_meas {f : Qu → ℝ} (hf : Measurable f) :
    Measurable (cond4 f) := by
  have h : Measurable (fun p => ∫ r, f (p,r) ∂unit) :=
    hf.stronglyMeasurable.integral_prod_right'.measurable
  exact ((h.add (hf.comp atomA_meas)).add (hf.comp atomB_meas)).div_const 3

lemma cond4_bdd {f : Qu → ℝ} (hb : ∀ x, |f x| ≤ C) (p : Tr) : |cond4 f p| ≤ C := by
  have ha := avg_bdd (ν := unit) (g := fun r => f (p,r)) fun r => hb _
  unfold cond4
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).2
  exact (abs_add_le _ _).trans (le_trans (add_le_add (abs_add_le _ _) (hb _))
    (by linarith [hb (atomA p)]))

lemma avg3 {f : Tr → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    (∫ x, f x ∂μ₃) = ∫ t, cond3 f t ∂unit := by
  have hi := bounded (ν := unit.prod unit) (hf.comp lineA_meas) (fun x => hb _)
  have hj := bounded (ν := unit.prod unit) (hf.comp lineB_meas) (fun x => hb _)
  rw [μ₃,integral_smul_measure,integral_add_measure (bounded hf hb) (bounded hf hb),
    integral_map_of_stronglyMeasurable lineA_meas hf.stronglyMeasurable,
    integral_map_of_stronglyMeasurable lineB_meas hf.stronglyMeasurable,
    integral_prod (fun w => f (lineA w)) hi, integral_prod (fun w => f (lineB w)) hj]
  unfold cond3
  rw [integral_div,integral_add (f := fun t => ∫ r, f (lineA (t,r)) ∂unit)
    (g := fun t => ∫ r, f (lineB (t,r)) ∂unit) hi.integral_prod_left hj.integral_prod_left]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul]
  ring

lemma avg4 {f : Qu → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    (∫ x, f x ∂μ₄) = ∫ p, cond4 f p ∂μ₃ := by
  have hi := bounded (ν := μ₃.prod unit) hf hb
  have hj := bounded (ν := μ₃) (hf.comp atomA_meas) fun p => hb _
  have hk := bounded (ν := μ₃) (hf.comp atomB_meas) fun p => hb _
  unfold cond4
  rw [μ₄,integral_smul_measure,integral_add_measure (bounded hf hb) (bounded hf hb),
    integral_add_measure hi (bounded hf hb),
    integral_map_of_stronglyMeasurable atomA_meas hf.stronglyMeasurable,
    integral_map_of_stronglyMeasurable atomB_meas hf.stronglyMeasurable,
    integral_prod f hi,integral_div,
    integral_add (f := fun p => (∫ r, f (p,r) ∂unit)+f (atomA p))
      (g := fun p => f (atomB p)) (hi.integral_prod_left.add hj) hk,
    integral_add hi.integral_prod_left (g := fun p => f (atomA p)) hj]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul]
  ring

lemma cond3_eq {f : Tr → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ C)
    {m t : ℝ} (hm : 0 ≤ m) (ht : t ∈ Ioc m 1) :
    cond3 f t = third m t (fun s z => f (t,s,z)) := by
  have h₀ := hm.trans ht.1.le
  let A := fun u => f (lineA (t,u))
  let B := fun u => f (lineB (t,u))
  have ia := interval_bdd (f := A) (by unfold A; fun_prop) (fun _ => hb _)
  have ib := interval_bdd (f := B) (by unfold B; fun_prop) (fun _ => hb _)
  have a₀ : ∀ u ∈ Ioc 0 t, A u = f (t,u,u) := fun u hu => by simp [A,lineA,min_eq_right hu.2]
  have a₁ : ∀ u ∈ Ioc t 1, A u = f (t,u,t) := fun u hu => by simp [A,lineA,min_eq_left hu.1.le]
  have b₀ : ∀ u ∈ Ioc 0 t, B u = f (t,t,t) := fun u hu => by simp [B,lineB,max_eq_left hu.2]
  have b₁ : ∀ u ∈ Ioc t 1, B u = f (t,t,u) := fun u hu => by simp [B,lineB,max_eq_right hu.1.le]
  have iz := interval_bdd (f := fun s => f (t,s,s)) (by fun_prop) (fun _ => hb _)
  change ((∫ u, A u ∂unit)+(∫ u, B u ∂unit))/2 = _
  rw [unit,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (ia 0 t) (ia t 1),
    ← intervalIntegral.integral_add_adjacent_intervals (ib 0 t) (ib t 1),
    io_eq h₀ (g := fun u => f (t,u,u)) a₀,io_eq ht.2 (g := fun u => f (t,u,t)) a₁,
    io_const h₀ b₀,io_eq ht.2 (g := fun u => f (t,t,u)) b₁,third,
    intervalIntegral.integral_add_adjacent_intervals (iz 0 m) (iz m t)]
  ring

end
end OddSpin.Replica
