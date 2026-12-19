module

public import Capacity.Channel
public import Capacity.Parity

/-! The exact posterior-bias law of a finite binary-input experiment.
The prior on a bit is uniform. -/
@[expose] public section
namespace Capacity
open Real MeasureTheory Finset
noncomputable section

abbrev fair : FD B₂ := FD.unif B₂
abbrev BC := Ch B₂

theorem fair_apply (b : B₂) : fair b = 1/2 := by
  change (Fintype.card B₂:ℝ)⁻¹ = 1/2
  norm_num [B₂]

def spins (b : B₂) : ℝ := if b=0 then 1 else -1
@[simp] theorem spin_zero : spins 0 = 1 := by simp [spins]
@[simp] theorem spin_one : spins 1 = -1 := by simp [spins]
theorem spin_sq (b : B₂) : spins b ^ 2 = 1 := by unfold spins; split <;> norm_num

theorem bin_case {P : B₂ → Prop} (h0 : P 0) (h1 : P 1) (b : B₂) : P b := by
  have hh : b = 0 ∨ b = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) b
  rcases hh with rfl|rfl <;> assumption

theorem spin_add (a b : B₂) : spins (a+b) = spins a * spins b := by
  revert a b
  apply bin_case <;> apply bin_case <;> norm_num [spins,B₂]

namespace FD
theorem binary_sum (q : FD B₂) : q 0 + q 1 = 1 := by
  simpa only [Fin.sum_univ_two] using q.total

def magnetic (q : FD B₂) : Bias :=
  ⟨q 0 - q 1,by
    constructor <;> linarith only [q.binary_sum,q.nn 0,q.nn 1]⟩

theorem mag_spin (q : FD B₂) : (q.magnetic : ℝ) = q.E spins := by
  simp [magnetic,E,Fin.sum_univ_two,sub_eq_add_neg]

theorem mag_id (q : FD B₂) : 1 - (q.magnetic:ℝ)^2 = 4*q 0*q 1 := by
  change 1 - (q 0 - q 1)^2 = _
  nlinarith only [congrArg (fun z : ℝ ↦ z^2) q.binary_sum]

theorem bin_ent (q : FD B₂) : q.ent = bits q.magnetic := by
  have h : (1 - (q.magnetic:ℝ))/2 = q 1 := by
    change (1-(q 0-q 1))/2 = q 1
    linarith only [q.binary_sum]
  have h' : 1-q 1 = q 0 := by linarith only [q.binary_sum]
  rw [bits,h,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,h']
  simp only [ent,E,Fin.sum_univ_two,lb,Real.negMulLog_def]
  ring

variable {A : Type} [Fintype A]
def atomic (p : FD A) (f : A → Bias) : Law :=
  ⟨∑ a, ENNReal.ofReal (p a) • Measure.dirac (f a), by
    constructor
    rw [_root_.sum_apply]
    simp only [_root_.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ p.nn a),p.one,ENNReal.ofReal_one]⟩

theorem atomic_E (p : FD A) (f : A → Bias) (g : Bias → ℝ) :
    (∫ b, g b ∂(p.atomic f : Measure Bias)) = p.E fun a ↦ g (f a) := by
  change (∫ b, g b ∂∑ a, ENNReal.ofReal (p a) • Measure.dirac (f a)) = _
  rw [integral_finsetSum_measure]
  · apply Fintype.sum_congr
    intro a
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (p.nn _),smul_eq_mul]
  · intro a _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

end FD

namespace Ch
abbrev observed (x : BC) := fair.bind x.law
abbrev posterior (x : BC) := fair.post x.law
abbrev bias (x : BC) (y : x.Y) := (x.posterior y).magnetic
def spectrum (x : BC) : Law := x.observed.atomic x.bias

theorem spectrum_moment (x : BC) (i : ℕ) :
    moment x.spectrum i = x.observed.E (fun y ↦ ((x.bias y:ℝ)^2)^(i+1)) :=
  FD.atomic_E x.observed x.bias (monomial i)

theorem spectrum_H (x : BC) : H x.spectrum = x.residual fair := by
  rw [H,spectrum,FD.atomic_E,residual_post]
  exact FD.agree _ fun y ↦ (FD.bin_ent _).symm

theorem observed_eq (x : BC) (y : x.Y) :
    x.observed y = (x.law 0 y + x.law 1 y)/2 := FD.fair_E (fun a ↦ x.law a y)

theorem back (x : BC) (b : B₂) (y : x.Y) :
    x.observed y * x.posterior y b = x.law b y/2 := by
  rw [observed,posterior,FD.bayes,fair_apply]
  ring

theorem unnorm (x : BC) (b : B₂) (y : x.Y) :
    x.law b y = (2 * x.observed y)*x.posterior y b := by linarith only [x.back b y]

end Ch
end
end Capacity

