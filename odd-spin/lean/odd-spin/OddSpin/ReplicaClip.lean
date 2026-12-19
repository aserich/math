module
public import OddSpin.Replicon
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Replica
noncomputable section
open Set


/-!
## Passage to square-integrable directions

Truncate before subtracting the mean on the upper plateau. The mean
of the truncation tends to zero, so the sequence after centering
has an integrable square envelope. The two coordinates of each
path-pair law need not be independent.
-/

def cut (u : ℝ → ℝ) (n : ℕ) (s : ℝ) :=
  if |u s| ≤ n then u s else 0

def offset (m : ℝ) (u : ℝ → ℝ) (n : ℕ) :=
  (∫ t in m..1, cut u n t) / (1-m)

def center (m : ℝ) (u : ℝ → ℝ) (n : ℕ) (s : ℝ) := cut u n s - offset m u n

variable {u v : ℝ → ℝ} {m : ℝ} {n : ℕ}

@[fun_prop] lemma cut_meas (hu : Measurable u) : Measurable (cut u n) :=
  hu.ite (measurableSet_le (continuous_abs.measurable.comp hu) measurable_const) measurable_const

@[fun_prop] lemma center_meas (hu : Measurable u) : Measurable (center m u n) :=
  (cut_meas hu).sub_const _

lemma cut_le (u : ℝ → ℝ) (n : ℕ) (s : ℝ) : |cut u n s| ≤ n := by
  unfold cut;split <;> simp [*]

lemma cut_abs (u : ℝ → ℝ) (n : ℕ) (s : ℝ) : |cut u n s| ≤ |u s| := by
  unfold cut;split <;> simp

lemma cut_limit (u : ℝ → ℝ) (s : ℝ) : Tendsto (fun n => cut u n s) atTop (𝓝 (u s)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |u s|)] with n hn
  exact (ite_eq_left hn).symm

lemma offset_limit (hm : 0 ≤ m) (hm' : m ≤ 1) (hu : Measurable u) (hu₂ : MemLp u 2 unit)
    (hz : (∫ t in m..1, u t) = 0) : Tendsto (offset m u) atTop (𝓝 0) := by
  have hi : IntegrableOn u (Ioc m 1) :=
    (hu₂.integrable (by norm_num)).mono_measure
      (Measure.restrict_mono (Ioc_subset_Ioc_left hm) le_rfl)
  have he : Tendsto (fun n => ∫ t in m..1, cut u n t) atTop (𝓝 (∫ t in m..1, u t)) := by
    simp_rw [intervalIntegral.integral_of_le hm']
    exact tendsto_integral_of_dominated_convergence (fun t => |u t|)
      (fun _ => (cut_meas hu).aestronglyMeasurable)
      hi.abs (fun n => Eventually.of_forall fun s => (Real.norm_eq_abs _).trans_le (cut_abs u n s))
      (Eventually.of_forall (cut_limit u))
  rw [hz] at he
  unfold offset
  simpa only [zero_div] using he.div_const (1-m)

lemma center_bdd (m : ℝ) (u : ℝ → ℝ) (n : ℕ) (s : ℝ) :
    |center m u n s| ≤ (n:ℝ) + |offset m u n| :=
  (abs_sub _ _).trans (add_le_add_left (cut_le u n s) _)

lemma centered (hm' : m ≤ 1) (hu : Measurable u) (n : ℕ) :
    (∫ t in m..1, center m u n t) = 0 := by
  rcases hm'.eq_or_lt with rfl|h
  · simp
  unfold center
  rw [intervalIntegral.integral_sub (interval_bdd (cut_meas hu) (cut_le _ n) _ _)
      intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,offset,
    mul_div_cancel₀ _ (sub_pos.mpr h).ne',sub_self]

lemma center_limit (h : Tendsto (offset m u) atTop (𝓝 0)) (s : ℝ) :
    Tendsto (fun n => upper m (center m u n) s) atTop (𝓝 (upper m u s)) := by
  by_cases hs : m < s
  · simpa only [upper,ite_eq_left hs,center,sub_zero] using (cut_limit u s).sub h
  · simp only [upper,ite_eq_right hs];exact tendsto_const_nhds

variable {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℝ}

theorem PairLaw.eval_limit (K : PairLaw Ω) (hf : Measurable f) (h₁ : ∀ s, |f s| ≤ 1)
    (hu : Measurable u) (hv : Measurable v) (hu₂ : MemLp u 2 unit) (hv₂ : MemLp v 2 unit)
    (h : Tendsto (offset m u) atTop (𝓝 0)) :
    Tendsto (fun n => K.eval f (upper m (center m u n)) (cut v n)) atTop
      (𝓝 (K.eval f (upper m u) v)) := by
  have hi : Integrable (fun s => u (K.left s)^2) K.law :=
    K.fst.integrable_comp_of_integrable hu₂.integrable_sq
  have hj : Integrable (fun s => v (K.right s)^2) K.law :=
    K.snd.integrable_comp_of_integrable hv₂.integrable_sq
  have hk : Integrable (fun _ => (1:ℝ)) K.law := K.fst.integrable_comp_of_integrable (integrable_const _)
  unfold PairLaw.eval
  apply tendsto_integral_filter_of_dominated_convergence
    (fun s => u (K.left s)^2 + 1 + v (K.right s)^2)
  · refine Eventually.of_forall fun n => Measurable.aestronglyMeasurable ?_
    exact (hf.mul ((upper_meas (center_meas hu)).comp K.fst.measurable)).mul
      ((cut_meas hv).comp K.snd.measurable)
  · filter_upwards [h.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with n hn
    filter_upwards with s
    simp only [Real.norm_eq_abs,abs_mul]
    have hb : |upper m (center m u n) (K.left s)| ≤ |u (K.left s)| + 1 :=
      (upper_abs _ _ _).trans ((abs_sub _ _).trans
        (add_le_add (cut_abs _ _ _) hn.le))
    refine (mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (h₁ s))
      (cut_abs _ _ _) (abs_nonneg _) (abs_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans ?_
    nlinarith [sq_abs (u (K.left s)),sq_abs (v (K.right s)),
      sq_nonneg (|u (K.left s)| - |v (K.right s)|),sq_nonneg (|v (K.right s)| - 1)]
  · exact (hi.add hk).add hj
  · exact Eventually.of_forall fun s =>
      (tendsto_const_nhds.mul (center_limit h (K.left s))).mul (cut_limit v (K.right s))

end
end OddSpin.Replica
