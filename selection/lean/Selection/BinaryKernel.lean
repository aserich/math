module
public import Selection.ScalarSeries
public import Selection.BetheDerivative

/-! The binary second variation as a sum of squares with signed coefficients. -/
@[expose] public section
open Real Finset Filter Topology Selection
noncomputable section
namespace Sparse.Binary
variable {μ ν ρ τ : Trial Bool} {c δ z r : ℝ} {p : Law}

def K (c δ : ℝ) (x y : Law) := phi (c+δ*mean x*mean y)
def kernel (c δ : ℝ) (μ ν : Trial Bool) := av μ (fun x => av ν (K c δ x))

theorem K_ct (c δ : ℝ) : Continuous (Function.uncurry (K c δ)) :=
  phi_ct.comp (continuous_const.add
    ((continuous_const.mul (mean_ct.comp continuous_fst)).mul (mean_ct.comp continuous_snd)))

theorem K_avg (c δ : ℝ) (ν : Trial Bool) : Continuous (fun x => av ν (K c δ x)) :=
  av_vary continuous_const (K_ct _ _)

theorem kernel_symm (c δ : ℝ) (μ ν : Trial Bool) : kernel c δ μ ν = kernel c δ ν μ := by
  rw [kernel,kernel,av_swap μ ν (K_ct c δ)]
  exact congrArg (av ν) (funext fun x => congrArg (av μ) (funext fun y => by
    dsimp [K]; rw [mul_right_comm]))

theorem probe_mark (c δ : ℝ) (ν : Trial Bool) (x : Law) :
    probe ν (mark c δ (mean x)) = av ν (K c δ x) := by
  apply congrArg (av ν)
  funext y
  unfold ridge K
  congr 1
  norm_num [Selection.Dist.E,mark,spin,Fintype.sum_bool,mean]
  linear_combination c * one y

theorem cross_kernel (c δ : ℝ) (μ ν : Trial Bool) :
    cross (link c δ) μ ν = 2 * kernel c δ μ ν := by
  simp only [cross,Fin.sum_univ_two,first,second,probe_mark,batch,Fin.cons_zero]
  simp [kernel,Fin.cons_zero,two_mul]

theorem kernel_chord (p : Law) (c δ : ℝ) (μ ν ρ : Trial Bool) (s : ℝ) :
    kernel c δ (chord p μ ν s) ρ = (1-clip01 s)*kernel c δ μ ρ + clip01 s*kernel c δ ν ρ :=
  chord_eval p μ ν s (K_avg c δ ρ)

theorem slot_kernel (c δ : ℝ) (μ ν ρ : Trial Bool) :
    slotSlope (link c δ) μ ν ρ = 2 * (kernel c δ ν ρ - kernel c δ μ ρ) := by
  obtain ⟨D,hD,he,h0⟩ := cross_secant (atom true) (link c δ) μ ν continuous_id'
    (continuous_const (y:=ρ))
  rw [← h0 0 clip01_zero]
  refine tendsto_nhds_unique_of_eventuallyEq
    (hD.continuousWithinAt (s:=Set.Ioi (0:ℝ))).tendsto tendsto_const_nhds ?_
  filter_upwards [near01] with s hs
  have hh := he s
  rw [cross_kernel,cross_kernel,kernel_chord] at hh
  apply mul_left_cancel₀ (show clip01 s ≠ 0 from (clip01_eq ⟨hs.1.le,hs.2⟩).trans_ne hs.1.ne')
  linarith

theorem scaled_phi (hc : 0 < c) (h : |z| < 1) : phi (c*(1-z)) =
    phi c - (c*log c)*z + c*phi (1-z) := by
  have hh := sub_pos.mpr (lt_of_le_of_lt (le_abs_self z) h)
  rw [phi,log_mul hc.ne' hh.ne']
  unfold phi
  ring

theorem line_series (ν : Trial Bool) (hr : |r| < 1) {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n => coeff r n * x^(n+2) * moment ν (n+2))
      (av ν fun y => phi (1-r*(x*mean y))) := by
  let g := fun (i : ℕ) (y : Law) => coeff r i * x^(i+2) * mean y^(i+2)
  have he (n : ℕ) : av ν (g n) = coeff r n * x^(n+2) * moment ν (n+2) :=
    av_left ν _ _
  simp only [← he]
  refine av_series ν (phi_series (show |(|r|)| < 1 by simpa using hr)).summable
    (fun n => continuous_const.mul (mean_ct.pow _)) ?_ ?_
  · intro n y
    simp only [g,abs_mul,coeff_abs,abs_pow]
    have hn : 0 ≤ coeff |r| n := by unfold coeff; positivity
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (range_mean y))).trans
      (mul_le_of_le_one_right hn (pow_le_one₀ (abs_nonneg _) hx))
  intro y
  have hy : |x*mean y| ≤ 1 := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans (range_mean y)
  have hz : |r*(x*mean y)| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) hy) hr
  convert phi_series hz using 1
  funext n
  rw [coeff_balance,mul_pow,← mul_assoc]

theorem pair_series (μ ν : Trial Bool) (hr : |r| < 1) :
    HasSum (fun n => coeff r n * moment μ (n+2) * moment ν (n+2))
      (av μ fun x => av ν fun y => phi (1-r*(mean x*mean y))) := by
  let g := fun (n : ℕ) (x : Law) => coeff r n * mean x^(n+2) * moment ν (n+2)
  have he (n : ℕ) : av μ (g n) = coeff r n * moment μ (n+2) * moment ν (n+2) := by
    unfold g moment
    rw [av_right,av_left]
  simp only [← he]
  refine av_series μ (phi_series (show |(|r|)| < 1 by simpa using hr)).summable
    (fun n => (continuous_const.mul (mean_ct.pow _)).mul continuous_const) ?_
    (fun x => line_series ν hr (range_mean x))
  intro i x
  simp only [g,abs_mul,coeff_abs,abs_pow]
  exact (mul_le_of_le_one_right (by unfold coeff; positivity) (moment_abs ν _)).trans
    (mul_le_of_le_one_right (by unfold coeff; positivity) (pow_le_one₀ (abs_nonneg _) (range_mean x)))

theorem scale_inner (hc : 0 < c) (hr : |δ| < c) (x : Law) (ν : Trial Bool) :
    av ν (K c δ x) = phi c + (log c * δ * mean x)*av ν mean +
      c * av ν (fun y => phi (1-(-δ/c)*(mean x*mean y))) := by
  have ha (y : Law) : |(-δ/c)*(mean x*mean y)| < 1 := by
    rw [abs_mul,abs_mul,abs_div,abs_neg,abs_of_pos hc]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_left (abs_nonneg _) (range_mean x)).trans (range_mean y)))
      ((div_lt_one hc).mpr hr)
  have he (y : Law) : K c δ x y = phi c + (log c * δ * mean x)*mean y +
        c * phi (1-(-δ/c)*(mean x*mean y)) := by
    rw [K,show c + δ*mean x*mean y = c*(1-(-δ/c)*(mean x*mean y)) by field_simp; ring,
      scaled_phi hc (ha y)]
    field_simp
    ring
  have hh : Continuous (fun y => phi (1-(-δ/c)*(mean x*mean y))) :=
    phi_ct.comp (continuous_const.sub (continuous_const.mul (continuous_const.mul mean_ct)))
  rw [funext he,av_add ν (f:=fun y => phi c+(log c*δ*mean x)*mean y)
    (g:=fun y => c*phi (1-(-δ/c)*(mean x*mean y)))
    (continuous_const.add (continuous_const.mul mean_ct))
    (continuous_const.mul hh),av_add ν (g:=fun y => log c*δ*mean x*mean y)
      continuous_const (continuous_const.mul mean_ct),
    av_const,av_left,av_left]

theorem kernel_series (μ ν : Trial Bool) (hc : 0 < c) (hr : |δ| < c) :
    HasSum (fun n => c * (coeff (-δ/c) n * moment μ (n+2) * moment ν (n+2)))
      (kernel c δ μ ν - (phi c + log c*δ*av μ mean*av ν mean)) := by
  have hp : |(-δ/c)| < 1 := by rw [abs_div,abs_neg,abs_of_pos hc];exact (div_lt_one hc).mpr hr
  have hh : Continuous (fun x => av ν (fun y => phi (1-(-δ/c)*(mean x*mean y)))) :=
    av_vary continuous_const (phi_ct.comp (continuous_const.sub (continuous_const.mul
      ((mean_ct.comp continuous_fst).mul (mean_ct.comp continuous_snd)))))
  have he (x : Law) := scale_inner hc hr x ν
  simp only [kernel,he]
  have hg : Continuous (fun x => log c*δ*mean x*av ν mean) :=
    (continuous_const.mul mean_ct).mul continuous_const
  rw [av_add μ (f:=fun x => phi c + log c*δ*mean x*av ν mean)
    (g:=fun x => c*av ν (fun y => phi (1-(-δ/c)*(mean x*mean y))))
    (continuous_const.add hg) (continuous_const.mul hh),
    av_add μ continuous_const hg,av_const,av_right,av_left,av_left,add_sub_cancel_left]
  exact (pair_series μ ν hp).mul_left c

def quadratic (c δ : ℝ) (μ ν : Trial Bool) :=
  (kernel c δ ν ν - kernel c δ μ ν) - (kernel c δ ν μ - kernel c δ μ μ)

theorem quadratic_series (hr : |δ| < c) (hm : Bary p μ) (hn : Bary p ν) :
    HasSum (fun n => c * coeff (-δ/c) n * (moment ν (n+2)-moment μ (n+2))^2)
      (quadratic c δ μ ν) := by
  have hc := (abs_nonneg _).trans_lt hr
  have hs := ((kernel_series ν ν hc hr).sub (kernel_series μ ν hc hr)).sub
    ((kernel_series ν μ hc hr).sub (kernel_series μ μ hc hr))
  rw [mean_av hm,mean_av hn] at hs
  convert hs using 1
  · funext n; ring
  · unfold quadratic; ring

theorem quadratic_strict (hr : |δ| < c) (hs : δ < 0) (hm : Bary p μ) (hn : Bary p ν)
    (hne : ν ≠ μ) : 0 < quadratic c δ μ ν := by
  have hc := (abs_nonneg _).trans_lt hr
  have ha (n : ℕ) := coeff_pos (div_pos (neg_pos.mpr hs) hc) n
  have he : ¬ ∀ n : ℕ, moment ν (n+2) = moment μ (n+2) :=
    fun h => hne (moments_ext hn hm h)
  obtain ⟨i,hi⟩ := not_forall.mp he
  have hh := quadratic_series hr hm hn
  rw [← hh.tsum_eq]
  exact lt_of_lt_of_le (mul_pos (mul_pos hc (ha i)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi)))
    (hh.summable.le_tsum i (fun n _ => mul_nonneg (mul_pos hc (ha n)).le (sq_nonneg _)))

theorem second_eq (c δ : ℝ) (μ ν : Trial Bool) :
    secondVariation (link c δ) μ ν = 2 * quadratic c δ μ ν := by
  rw [secondVariation,slot_kernel,slot_kernel,quadratic]
  ring
