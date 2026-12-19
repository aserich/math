module
public import OddSpin.Ultrametric
public import OddSpin.SplitIntegral

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace OddSpin.Tree
noncomputable section
open Replica

/-! # The continuous prescribed-tree law -/

variable {T : Shape} {j i n : ℕ} {f g : Shape → ℝ} {C : ℝ}

def branch (n i : ℕ) (μ : Measure Shape) : Measure Shape :=
  (μ.prod unit).map (fun x => add x.1 n i x.2)

def next (n : ℕ) (μ : Measure Shape) : Measure Shape :=
  (n:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, branch n i μ

def law : ℕ → Measure Shape
  | 0 => Measure.dirac 0
  | 1 => Measure.dirac (add 0 0 0 0)
  | n+2 => next (n+1) (law (n+1))

lemma law_step (h : 0 < n) : law (n+1) = next n (law n) := by
  cases n with
  | zero => omega
  | succ n => rfl

instance branch_prob (n i : ℕ) {μ : Measure Shape} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (branch n i μ) :=
  ⟨by rw [branch,Measure.map_apply (add_meas _ _) MeasurableSet.univ]; simp⟩

lemma next_prob (hn : 0 < n) {μ : Measure Shape} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (next n μ) := by
  constructor
  simp [next,ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne')
    (ENNReal.natCast_ne_top n)]

instance prob (n : ℕ) : IsProbabilityMeasure (law n) := by
  induction n with
  | zero => unfold law; infer_instance
  | succ n ih =>
    rcases n with _|n
    · unfold law; infer_instance
    exact next_prob (n:=n+1) (μ:=law (n+1)) (by omega)

def fresh (n : ℕ) (T : Shape) (f : Shape → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ∫ t, f (add T n i t) ∂unit

lemma fresh_meas (n : ℕ) (hf : Measurable f) : Measurable fun T => fresh n T f :=
  Finset.measurable_fun_sum _ fun i _ => (hf.comp (add_meas n i)).stronglyMeasurable.integral_prod_right'.measurable

lemma fresh_bd (n : ℕ) (T : Shape) (h : ∀ U, |f U| ≤ C) : |fresh n T f| ≤ n*C := by
  have h₁ : ∀ i, |∫ t, f (add T n i t) ∂unit| ≤ C := fun i => avg_bdd (fun _ => h _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => h₁ i)).trans ?_)
  simp

lemma fresh_const (n : ℕ) (T : Shape) (b : ℝ) : fresh n T (fun _ => b) = n*b := by
  simp [fresh]

lemma fresh_congr
    (h : ∀ i < n, ∀ t ∈ Icc (0:ℝ) 1, f (add T n i t) = g (add T n i t)) :
    fresh n T f = fresh n T g := by
  unfold fresh
  refine Finset.sum_congr rfl fun i hi => integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))]
    with t ht using h i (Finset.mem_range.mp hi) t (Ioc_subset_Icc_self ht)

lemma next_integral (n : ℕ) {μ : Measure Shape} [IsProbabilityMeasure μ]
    (hf : Measurable f) (hb : ∀ T, |f T| ≤ C) :
    ∫ U, f U ∂(next n μ) = (n:ℝ)⁻¹ * ∫ T, fresh n T f ∂μ := by
  rw [next,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,
    integral_finsetSum_measure (fun i _ => bounded (ν:=branch n i μ) hf hb)]
  unfold fresh
  have h (i : ℕ) : Integrable (fun T => ∫ t, f (add T n i t) ∂unit) μ :=
    bounded (hf.comp (add_meas n i)).stronglyMeasurable.integral_prod_right'.measurable (fun _ => avg_bdd (fun _ => hb _))
  rw [integral_finsetSum _ fun i _ => h i]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [branch,integral_map (add_meas _ _).aemeasurable hf.aestronglyMeasurable,
    integral_prod (f:=fun x => f (add x.1 n i x.2)) (bounded (hf.comp (add_meas _ _)) (fun _ => hb _))]

lemma grow_integral (hn : 0 < n) (hf : Measurable f) (hb : ∀ T, |f T| ≤ C) :
    ∫ U, f U ∂(law (n+1)) = (n:ℝ)⁻¹ * ∫ T, fresh n T f ∂(law n) := by
  rw [law_step hn,next_integral n hf hb]

theorem valid_ae (n : ℕ) : ∀ᵐ T ∂law n, Valid n T := by
  have h₀ : Valid 0 0 := by constructor <;> simp
  induction n with
  | zero => simpa only [law,ae_dirac_iff (valid_meas _)] using h₀
  | succ n ih =>
    rcases n with _|n
    · rw [law]
      exact (ae_dirac_iff (valid_meas _)).mpr (h₀.add_valid _ (by constructor <;> norm_num))
    rw [law]
    have he (i : ℕ) : ∀ᵐ T ∂branch (n+1) i (law (n+1)), Valid (n+2) T := by
      refine (ae_map_iff (add_meas _ _).aemeasurable (valid_meas _)).mpr ?_
      have hh : ∀ᵐ t ∂unit, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
      filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae ih,measurePreserving_snd.quasiMeasurePreserving.ae hh]
        with p hp hq using hp.add_valid i (Ioc_subset_Icc_self hq)
    apply Measure.ae_smul_measure
    rw [ae_finsetSum_measure_iff]
    exact fun i _ => he i

end
end OddSpin.Tree
