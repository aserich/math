module
public import OddSpin.DoubleShift

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The Poisson site cost on the full one-step domain -/
open Set OneStep Real Moment ProbabilityTheory
variable {n : ℕ} {a m c : ℝ} {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  {X : Base Ω S} {z : Directing}

lemma iid2 (μ : Directing) {f : (Fin (n+2) → Child) → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂(iid μ (n+2)).toMeasure) =
      ∫ x : (Child × Child) × (Fin n → Child), f (push x.1.2 (push x.1.1 x.2))
        ∂(μ.toMeasure.prod μ.toMeasure).prod (iid μ n).toMeasure := by
  let g (x : (Child × Child) × (Fin n → Child)) := f (push x.1.2 (push x.1.1 x.2))
  have hg : Continuous g := by unfold g;fun_prop
  have hi : Integrable g ((μ.toMeasure.prod μ.toMeasure).prod (iid μ n).toMeasure) := cont_int hg
  rw [iid_head μ hf, integral_prod _ hi,integral_prod_symm _ hi.integral_prod_left]
  apply integral_congr_ae
  filter_upwards with j
  exact iid_head μ (f:=fun y => f (push j y)) (by fun_prop)

lemma zero_cost (hn : n ≤ 1) (a m : ℝ) (z : Directing) : oneRevenue a m z n = 0 := by
  have he (r : Fin n → Val) (b : Fin n → Bool) : terminalPower m (bundlePair a r b) = 1 := by
    change (partition (scaleVec a r) b)^m = _
    have ht (x : Fin n → ℝ) : partition x b = 1 := by
      interval_cases n
      · simp [partition,OneStep.up,down]
      · simp [partition,OneStep.up,down]
    rw [ht,one_rpow]
  have hw (r : Fin n → Val) : toll a (terminalPower m) r = 1 := by
    simp only [toll,he,mul_one,fair_sum]
  simp [oneRevenue,logPower,charge,hw]

lemma atDegree_eq (h : OneStep.Small a m) (g : Realizes X z) (n : ℕ) :
    atDegree X 0 a m n = oneRevenue a m z n := by
  match n with
  | 0 => rw [atDegree,zero_cost (by decide)]
  | 1 => rw [atDegree,zero_cost (by decide)]
  | n+2 =>
    let f (x : (Child × Child) × (Fin n → Child)) :=
      logPower a m (push x.1.2 (push x.1.1 x.2))
    have hc : Continuous f := by
      unfold f;exact (logPower_cont h _).comp (by fun_prop)
    have ht := (g.law_root.prod g.law_root).prod
      (preserve_vec (fun _ : Fin n => g.law_root))
    rw [atDegree,oneRevenue,iid2 z (logPower_cont h _)]
    change _ = ∫ x, f x ∂(z.toMeasure.prod z.toMeasure).prod
      (Measure.pi (fun _ : Fin n => z.toMeasure))
    rw [←ht.map_eq,integral_map ht.measurable.aemeasurable hc.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with w
    rw [localLog,quenched_zero,←reduced_charge h g]
    rfl

lemma oneRevenue_bound (h : OneStep.Small a m) (z : Directing) (n : ℕ) :
    |oneRevenue a m z n| ≤ n * log 2 := by
  have hh (w : Fin n → Child) : logPower a m w ∈ Icc (log (lower n)) (log (upper n)) :=
    log_mem (lower_pos n) (charge_mem h w)
  have he := int_mem (iid z n).toMeasure (logPower_cont h n).measurable hh
  simp only [lower,upper,log_pow,log_div one_ne_zero (two_ne_zero : (2:ℝ)≠0),
    log_one,zero_sub,mul_neg] at he
  exact abs_le.mpr he

theorem site_value_at (hc : 0 ≤ c) (ha : Tiny a) (hm : m ∈ Ioo (0:ℝ) 1) (g : Realizes X z) :
    OneStep.site X 0 a m (intensity c a) / m = Layer.S c a (symmetric m z) := by
  obtain ⟨P,hP⟩ := approximate_direct z
  have h := small_fan ha hm
  have ht := (solution_graph hc ha (sym_mem hm z)).star_limit (u:= fun n => fanRecord hm (P n))
    hc (fan_limit hP hm)
  refine tendsto_nhds_unique ?_ ht
  change Tendsto (fun n => value c ha (fan m (P n))) atTop (𝓝 _)
  simp_rw [value,fan_price ha hm,integral_div]
  apply Tendsto.div_const
  unfold OneStep.site
  apply tendsto_integral_of_dominated_convergence (fun n : ℕ => (n:ℝ) * log 2)
  · exact fun _ => .of_discrete
  · exact (poisson_first _).mul_const _
  · intro j
    filter_upwards with n
    exact (Real.norm_eq_abs _).trans_le (oneRevenue_bound h _ _)
  filter_upwards with n
  rw [atDegree_eq h g]
  exact ((oneRevenue_cont h n).tendsto _).comp hP


end
end OddSpin.Layer
