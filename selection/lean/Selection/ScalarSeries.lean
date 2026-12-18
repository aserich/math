module
public import BinaryShift
public import Optimizers.Determination
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A uniformly summable expansion of the binary kernel. -/
@[expose] public section
open Real Finset Filter Topology MeasureTheory Selection
noncomputable section
namespace Sparse.Binary

def coeff (r : ℝ) (n : ℕ) := r^(n+2) / ((n+1:ℝ)*(n+2))

theorem phi_series {r : ℝ} (hr : |r| < 1) : HasSum (coeff r) (phi (1-r)) := by
  have hx := hasSum_pow_div_log_of_abs_lt_one hr
  have ht := (hasSum_nat_add_iff' 1).mpr hx
  have hd := (hx.mul_left r).sub ht
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_add,pow_one,div_one] at hd
  convert hd using 1
  · funext i
    simp only [coeff,Nat.cast_add,Nat.cast_one]
    rw [show i+1+1 = i+2 by rfl,show (i:ℝ)+1+1 = i+2 by ring,pow_succ r (i+1)]
    field_simp
    ring
  · unfold phi
    ring

theorem coeff_abs (r : ℝ) (n : ℕ) : |coeff r n| = coeff |r| n := by
  simp [coeff,abs_div,abs_of_pos (show (0:ℝ) < (n+1:ℝ)*(n+2) by positivity)]

theorem coeff_balance (r z : ℝ) (n : ℕ) : coeff (r*z) n = coeff r n * z^(n+2) := by
  rw [coeff,coeff,mul_pow,div_mul_eq_mul_div]

theorem coeff_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < coeff r n := by
  unfold coeff; positivity

theorem av_series {Q : Type} [Fintype Q] (μ : Trial Q) {g : ℕ → Selection.Dist Q → ℝ}
    {f : Selection.Dist Q → ℝ} {w : ℕ → ℝ} (hw : Summable w) (hc : ∀ i, Continuous (g i))
    (h : ∀ i p, |g i p| ≤ w i) (hs : ∀ p, HasSum (fun i => g i p) (f p)) :
    HasSum (fun n => av μ (g n)) (av μ f) := by
  exact hasSum_integral_of_dominated_convergence (μ := (μ : Measure (Selection.Dist Q)))
    (F:=g) (f:=f) (fun i _ => w i) (fun i => (hc i).aestronglyMeasurable)
    (fun i => Eventually.of_forall fun p => (norm_eq_abs _).trans_le (h i p))
    (Eventually.of_forall fun _ => hw) (integrable_const _) (Eventually.of_forall hs)

def moment (μ : Trial Bool) (n : ℕ) := av μ fun x => mean x ^ n

theorem mean_ct : Continuous mean :=
  (Selection.Dist.continuous_apply true).sub (Selection.Dist.continuous_apply false)

theorem moment_abs (μ : Trial Bool) (n : ℕ) : |moment μ n| ≤ 1 := by
  have ha (p : Law) : |mean p ^ n| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (range_mean p)
  rw [abs_le]
  exact ⟨(av_const μ _).symm.trans_le (av_mono μ continuous_const (mean_ct.pow n)
    (fun p => (abs_le.mp (ha p)).1)),(av_mono μ (mean_ct.pow n) continuous_const
    (fun p => (abs_le.mp (ha p)).2)).trans_eq (av_const μ _)⟩

theorem mean_av {μ : Trial Bool} {p : Law} (hm : Bary p μ) : av μ mean = mean p := by
  unfold mean
  rw [av_sub μ (Selection.Dist.continuous_apply true)
    (Selection.Dist.continuous_apply false),hm,hm]

theorem moments_ext {μ ν : Trial Bool} {p : Law} (hm : Bary p μ) (hn : Bary p ν)
    (he : ∀ n : ℕ, moment μ (n+2) = moment ν (n+2)) : μ = ν := by
  have hmom (n : ℕ) : moment μ n = moment ν n := by
    match n with
    | 0 => simp [moment]
    | 1 => simp only [moment,pow_one,mean_av hm,mean_av hn]
    | n+2 => exact he n
  let f := fun (l : List Bool) (n : ℕ) (x : Law) => mean x ^ n * Optimizers.monoTest l x
  have hc (l n) : Continuous (f l n) := (mean_ct.pow n).mul (Optimizers.mono_ct l)
  have hh (l : List Bool) (n : ℕ) : av μ (f l n) = av ν (f l n) := by
    induction l generalizing n with
    | nil => simpa [f,Optimizers.monoTest,moment] using hmom n
    | cons i l ih =>
      have hil (x : Law) : f (i::l) n x = (1/2:ℝ)*f l n x + (spin i/2)*f l (n+1) x := by
        have hi : x i = 1/2 + spin i / 2 * mean x := by
          cases i <;> simp only [spin,mean,Bool.false_eq_true,↓reduceIte] <;> linarith [one x]
        simp only [f,Optimizers.monoTest,List.map_cons,List.prod_cons,hi,pow_succ]
        ring
      have ha (ξ : Trial Bool) : av ξ (f (i::l) n) =
          1/2*av ξ (f l n) + spin i/2*av ξ (f l (n+1)) := by
        rw [funext hil,av_add ξ (f:=fun x => (1/2:ℝ)*f l n x)
          (g:=fun x => spin i/2*f l (n+1) x) (continuous_const.mul (hc _ _))
          (continuous_const.mul (hc _ _)),av_left,av_left]
      rw [ha,ha,ih,ih]
  exact Optimizers.moments_determine fun l => by simpa [f] using hh l 0
