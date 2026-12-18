module
public import OnePool.BiasMoments
public import OnePool.Reindex
public import OnePool.Powers

/-! On symmetric laws the even moments identify the full distribution.
A single vanishing positive-order moment forces zero bias almost surely. -/
@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

variable {x y : Belief}

theorem mag_def (p : Bias) : mag p = p false - p true := by
  simp [mag,Selection.Dist.E,bit,sub_eq_neg_add]

@[simp] theorem mag_zero : mag fair = 0 := by rw [mag_def]; exact sub_self _

theorem mag_inj : Function.Injective mag := by
  intro p q he
  have hp : p true + p false = 1 := by simpa using p.one
  have hq : q true + q false = 1 := by simpa using q.one
  simp only [mag_def] at he
  exact Selection.Dist.ext fun i => by cases i <;> linarith

theorem flip_mag (p : Bias) : mag (permute flip p) = -mag p := by
  rw [mag_def,mag_def]
  change p true - p false = _
  ring

theorem odd_zero (hx : SymmetricLaw x) (n : ℕ) :
    av x (fun p => mag p ^ (2*n+1)) = 0 := by
  have H := hx (fun p => mag p ^ (2*n+1)) (mag_ct.pow (2*n+1))
  have eq : ((fun p => mag p ^ (2*n+1)) ∘ permute flip) =
      fun p => (-1:ℝ) * mag p ^ (2*n+1) := by
    funext p
    rw [Function.comp_apply,flip_mag,pow_succ,pow_succ,pow_mul,pow_mul,neg_sq]
    ring
  rw [eq,av_left] at H
  linarith

theorem moment_ext (hx : SymmetricLaw x) (hy : SymmetricLaw y)
    (h : ∀ i, moment x i = moment y i) : x = y := by
  apply powers_identify mag_ct mag_inj
  intro n
  rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
  · rw [hk,← two_mul]
    cases k with
    | zero => simp
    | succ k => exact h k
  rw [hk,odd_zero hx,odd_zero hy]

theorem mon_ct (n : ℕ) : Continuous fun p => mon n (mag p) := mag_ct.pow _

theorem moment_ct (n : ℕ) : Continuous fun x => moment x n := av_ct (mon_ct n)

theorem moment_range (x : Belief) (n : ℕ) : moment x n ∈ Set.Icc (0:ℝ) 1 :=
  ⟨moment_nn x n,(av_mono x (mon_ct n) continuous_const (fun p =>
    (le_abs_self _).trans (by rw [mon,abs_pow]; exact pow_le_one₀ (abs_nonneg _) (mag_bound p)))).trans_eq (av_const _ _)⟩

@[simp] theorem moment_zero (n : ℕ) : moment (pureLaw fair) n = 0 := by
  rw [OnePool.moment,av_pure,mag_zero,mon]; simp

theorem moment_pos (hx : x ≠ pureLaw fair) (n : ℕ) : 0 < moment x n := by
  refine lt_of_le_of_ne (moment_nn x n) fun he => hx ?_
  have hz : (fun p => mon n (mag p)) =ᵐ[(x : Measure Bias)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => mon_nn n _) (av_int x (mon_ct n))).mp he.symm
  apply av_ext
  intro f _
  rw [av_pure,← av_const x (f fair)]
  refine integral_congr_ae ?_
  filter_upwards [hz] with p hp
  have hm : mag p ^ (2*(n+1)) = 0 := hp
  exact congrArg f (mag_inj ((eq_zero_of_pow_eq_zero hm).trans mag_zero.symm))

theorem moment_chord (x y : Belief) (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    moment (chord fair x y s) n = (1-s) * moment x n + s * moment y n :=
  chord_eval fair x y hs (mon_ct n)
end Codes.Density
