module

public import OddSpin.FindReference

@[expose] public section
open MeasureTheory Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-!
# Layer-cake identities

The time coordinate is a variance. The formulas here work for any
probability space, including a change of measure on the split time.
-/

def flag (r t : ℝ) : ℝ := if r ≤ t then 1 else 0

lemma on_bd (r t : ℝ) : |flag r t| ≤ 1 := by unfold flag; split <;> simp
lemma on_nonneg (r t : ℝ) : 0 ≤ flag r t := by unfold flag; split <;> simp

lemma on_mono (r : ℝ) : Monotone (flag r) := by
  intro x y h
  unfold flag
  split <;> split <;> norm_num; linarith

lemma on_anti (t : ℝ) : Antitone (fun r => flag r t) := by
  intro x y h
  simp only [flag]
  split <;> split <;> norm_num; linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {u v : Ω → ℝ} {c : ℝ}

def cdfOf (μ : Measure Ω) (u : Ω → ℝ) (t : ℝ) := ∫ z, flag (u z) t ∂μ

lemma on_int (h : Measurable u) (t : ℝ) : Integrable (fun z => flag (u z) t) μ :=
  Replica.bounded ((on_anti t).measurable.comp h) (fun _ => on_bd _ _)

lemma cdf_mono (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Measurable u) :
    Monotone (cdfOf μ u) := fun _ _ hxy =>
  integral_mono (on_int h _) (on_int h _) (fun _ => on_mono _ hxy)

lemma cdf (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Measurable u) :
    CDF (cdfOf μ u) :=
  ⟨⟨(cdf_mono μ h).measurable,fun _ =>
    ⟨integral_nonneg fun _ => on_nonneg _ _,
      (le_abs_self _).trans (Replica.avg_bdd (fun _ => on_bd _ _))⟩⟩,cdf_mono μ h⟩

omit [IsProbabilityMeasure μ] in
lemma cdf_ae (h : u =ᵐ[μ] v) : cdfOf μ u = cdfOf μ v := by
  ext t
  exact integral_congr_ae (h.mono fun _ he => congrArg (fun r => flag r t) he)

lemma on_area {a : ℝ} (ha : a ∈ Icc (0:ℝ) c) :
    (∫ t in (0:ℝ)..c, flag a t) = c-a := by
  have hi (x y : ℝ) := (on_mono a).intervalIntegrable (μ:=volume) (a:=x) (b:=y)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a c),
    eq_integral (f:=flag a) (g:=fun _ => 0) ha.1 (fun t h => by simp [flag,not_le.mpr h.2]),
    eq_integral (f:=flag a) (g:=fun _ => 1) ha.2 (fun t h => by simp [flag,h.1.le])]
  simp

lemma on_dist_le {a b : ℝ} (ha : a ∈ Icc (0:ℝ) c) (hb : b ∈ Icc (0:ℝ) c) (hab : a ≤ b) :
    (∫ t in (0:ℝ)..c, |flag a t-flag b t|) = |a-b| := by
  have he : ∀ t, |flag a t - flag b t| = flag a t - flag b t :=
    fun t => abs_of_nonneg (sub_nonneg.mpr (on_anti t hab))
  simp_rw [he]
  rw [intervalIntegral.integral_sub ((on_mono _).intervalIntegrable)
    ((on_mono _).intervalIntegrable),on_area ha,on_area hb,abs_of_nonpos (sub_nonpos.mpr hab)]
  ring

lemma on_dist {a b : ℝ} (ha : a ∈ Icc (0:ℝ) c) (hb : b ∈ Icc (0:ℝ) c) :
    (∫ t in (0:ℝ)..c, |flag a t-flag b t|) = |a-b| := by
  rcases le_total a b with h|h
  · exact on_dist_le ha hb h
  simpa only [abs_sub_comm (flag b _) (flag a _), abs_sub_comm b a] using on_dist_le hb ha h

lemma on_pair {a : ℝ} (ha : a ∈ Icc (0:ℝ) c) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in (0:ℝ)..c, flag a t*g t) = (∫ t in (0:ℝ)..c, g t) - (∫ t in (0:ℝ)..a, g t) := by
  have hi (x y) := ((on_mono a).intervalIntegrable (μ:=volume) (a:=x) (b:=y)).mul_continuousOn hg.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a c),
    eq_integral (g:=fun _ => 0) ha.1 (fun t h => by simp [flag,not_le.mpr h.2]),
    eq_integral (g:=g) ha.2 (fun t h => by simp [flag,h.1.le]),
    ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 a)
      (hg.intervalIntegrable a c)]
  simp

lemma on_prod (h : Measurable u) : Measurable fun p : ℝ × Ω => flag (u p.2) p.1 :=
  Measurable.ite (measurableSet_le (h.comp measurable_snd) measurable_fst)
    measurable_const measurable_const

lemma cdf_dist (μ : Measure Ω) [IsProbabilityMeasure μ] (hc : 0 ≤ c)
    (hu : Measurable u) (hv : Measurable v)
    (h : ∀ z, u z ∈ Icc (0:ℝ) c) (k : ∀ z, v z ∈ Icc (0:ℝ) c) :
    dist₁ 0 c (cdfOf μ u) (cdfOf μ v) ≤ ∫ z, |u z-v z| ∂μ := by
  let ν := volume.restrict (Ioc (0:ℝ) c)
  let F := fun t z => |flag (u z) t-flag (v z) t|
  have hi : Integrable (Function.uncurry F) (ν.prod μ) := by
    refine Replica.bounded (continuous_abs.measurable.comp ((on_prod hu).sub (on_prod hv))) (C:=1+1) (fun p => ?_)
    simp only [Function.uncurry,F,abs_abs]; exact (abs_sub _ _).trans (add_le_add (on_bd _ _) (on_bd _ _))
  have hj := ((cdf μ hu).gap (cdf μ hv).toProfile 0 c).1
  rw [dist₁,intervalIntegral.integral_of_le hc]
  refine (integral_mono hj hi.integral_prod_left ?_).trans_eq ?_
  · intro t
    change |(∫ z, flag (u z) t ∂μ)-(∫ z, flag (v z) t ∂μ)| ≤ ∫ z, F t z ∂μ
    rw [← integral_sub (on_int hu t) (on_int hv t)]
    exact abs_integral_le_integral_abs
  · refine (integral_integral_swap hi).trans ?_
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      simpa only [intervalIntegral.integral_of_le hc,F,ν] using on_dist (h z) (k z)



lemma eval_int {s t : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (hg : Continuous g) (hu : Measurable u) (h : ∀ z, u z ∈ Icc s t) :
    Integrable (fun z => g (u z)) μ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc s t) hg.continuousOn
  apply Replica.bounded (hg.measurable.comp hu) (C:=C)
  simpa only [Real.norm_eq_abs,Function.comp_apply] using fun z => hC (u z) (h z)

lemma cdf_test (μ : Measure Ω) [IsProbabilityMeasure μ] (hc : 0 ≤ c)
    (hu : Measurable u) (h : ∀ z, u z ∈ Icc (0:ℝ) c) (m : Coeff) (v : ℝ) :
    (∫ t in (0:ℝ)..c, cdfOf μ u t*gamma m v t) =
      total m v c - ∫ z, total m v (u z) ∂μ := by
  let ν := volume.restrict (Ioc (0:ℝ) c)
  let F := fun t z => flag (u z) t*gamma m v t
  have hi : Integrable (Function.uncurry F) (ν.prod μ) :=
    (((gamma_cont m v).intervalIntegrable 0 c).1.comp_fst μ).bdd_mul
      (on_prod hu).aestronglyMeasurable (c:=1)
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (on_bd _ _))
  have hi' := eval_int μ (total_cont (continuous_const (y:=m))
    (continuous_const (y:=v)) continuous_id) hu h
  rw [intervalIntegral.integral_of_le hc]
  simp_rw [cdfOf,← integral_mul_const]
  refine (integral_integral_swap hi).trans ?_
  trans ∫ z, total m v c-total m v (u z) ∂μ
  · apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      simpa only [intervalIntegral.integral_of_le hc,F,ν,total] using on_pair (h z) (gamma_cont m v)
  simp only [id] at hi'
  rw [integral_sub (integrable_const _) hi']
  simp

lemma cdf_pair {Λ : Type*} [MeasurableSpace Λ] {ν : Measure Λ} [IsProbabilityMeasure ν]
    {w : Λ → ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ] (hc : 0 ≤ c)
    (hu : Measurable u) (hw : Measurable w)
    (h : ∀ z, u z ∈ Icc (0:ℝ) c) (k : ∀ z, w z ∈ Icc (0:ℝ) c)
    (m : Coeff) (v : ℝ) :
    pairing 0 c (gamma m v) (cdfOf μ u) (cdfOf ν w) =
      ((∫ z, total m v (w z) ∂ν) - ∫ z, total m v (u z) ∂μ)/2 := by
  have hi := (cdf μ hu).int 0 c
  have hj := (cdf ν hw).int 0 c
  simp only [pairing,mul_div_assoc',sub_mul]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hi.mul_continuousOn (gamma_cont m v).continuousOn)
      (hj.mul_continuousOn (gamma_cont m v).continuousOn),cdf_test μ hc hu h,cdf_test ν hc hw k]
  ring

lemma site_congr {B C : ℝ → ℝ} (hc : 0 ≤ c) (h : CDF B) (k : CDF C)
    (he : ∀ t ∈ Ioc (0:ℝ) c, B t = C t) : site c B = site c C := by
  have hi := site_lip h k hc
  rw [dist₁,Replica.io_const hc (c:=0)
    (fun t ht => by rw [he t ht,sub_self,abs_zero]),mul_zero,zero_div] at hi
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)

end
end OddSpin.Heat

