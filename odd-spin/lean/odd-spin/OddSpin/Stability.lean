module

public import OddSpin.BlockLimit
public import OddSpin.Contraction

@[expose] public section
open MeasureTheory Filter Topology Set
namespace OddSpin.OneStep
noncomputable section

/-! The replicon eigenvalue is a normalized fourth power of sech. -/

variable {m v : ℝ}

theorem gaussianMoment_abs (hm : m ≤ 1) (hv : 0 < v) (j : ℕ) :
    |gaussianMoment m v j| ≤ 1 := by
  rw [gaussianMoment,abs_div,abs_of_pos (Z_pos hm hv),div_le_iff₀ (Z_pos hm hv),one_mul]
  apply abs_integral_le_integral_abs.trans
  refine integral_mono (moment_int hm v _).abs (tiltWeight_int hm v) fun t => ?_
  change |tiltWeight m t * Real.tanh t ^ (2*j)| ≤ _
  rw [abs_mul,abs_of_pos (tiltWeight_pos _ _)]
  exact mul_le_of_le_one_right (tiltWeight_pos _ _).le
    (Replica.abs_pow_le (Real.abs_tanh_lt_one _).le _)

def atMoment (m v : ℝ) :=
  (∫ x, tiltWeight m x * ((Real.cosh x)⁻¹)^4 ∂normal v) / Z m v

lemma sech_tanh (x : ℝ) : (Real.cosh x)⁻¹ ^ 4 =
    1-2*(Real.tanh x)^2+(Real.tanh x)^4 := by
  have hh : (Real.cosh x)⁻¹ ^ 2 = 1-(Real.tanh x)^2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have h := Real.cosh_sq_sub_sinh_sq x
    have hc := Real.cosh_pos x
    field_simp
    linarith
  rw [show (Real.cosh x)⁻¹ ^ 4 = ((Real.cosh x)⁻¹ ^ 2)^2 by ring,hh]
  ring

theorem atMoment_eq (hm : m ≤ 1) (h : 0 < v) :
    atMoment m v = 1 - 2*gaussianMoment m v 1 + gaussianMoment m v 2 := by
  have he : ∀ x, tiltWeight m x * ((Real.cosh x)⁻¹)^4 =
      tiltWeight m x - 2*(tiltWeight m x*Real.tanh x^2) + tiltWeight m x*Real.tanh x^4 := by
    intro x
    rw [sech_tanh]; ring
  have hi := tiltWeight_int hm v
  have hj := (moment_int hm v 2).const_mul 2
  have hk := moment_int hm v 4
  unfold atMoment gaussianMoment
  simp_rw [he]
  rw [integral_add (f := fun t => tiltWeight m t - 2*(tiltWeight m t * Real.tanh t ^ 2))
    (hi.sub hj) hk,integral_sub hi hj,integral_const_mul]
  norm_num
  change (Z m v - _ + _) / _ = _
  have hp := Z_pos hm h
  field_simp

theorem atMoment_nonneg (hm : m ≤ 1) (hv : 0 < v) : 0 ≤ atMoment m v :=
  div_nonneg (integral_nonneg fun x => mul_nonneg (tiltWeight_pos _ _).le
    (by positivity)) (Z_pos hm hv).le

theorem qt_nonneg (hm : m ≤ 1) (hv : 0 < v) :
    0 ≤ 1 - 2*gaussianMoment m v 1 + gaussianMoment m v 2 := by
  rw [← atMoment_eq hm hv]
  exact atMoment_nonneg hm hv

end
end OddSpin.OneStep

namespace OddSpin.Moment
noncomputable section
open OneStep

variable {m₀ v c q : ℝ} {p : ℕ} {m δ ρ ε : ℝ → ℝ}

def Stable (p : ℕ) (c q m₀ v : ℝ) : Prop :=
  c * slope p q * atMoment m₀ v < 1

lemma factor_zero (p : ℕ) (c q Q T : ℝ) :
    factor p c q Q T 0 0 0 = c * slope p q * (1 - 2*Q+T) := by
  unfold factor cost rem; ring

theorem Stable.eventual (h : Stable p c q m₀ v)
    (hm : m₀ ∈ Ioo (0:ℝ) 1) (hv : 0 < v)
    (ht : Tendsto m (𝓝[>] 0) (𝓝 m₀)) (hd : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hr : Tendsto ρ (𝓝[>] 0) (𝓝 0)) (he : Tendsto ε (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ a in 𝓝[>] 0, factor p c q (gaussianMoment (m a) v 1) (gaussianMoment (m a) v 2)
      (δ a) (ρ a) (ε a) < 1 := by
  have hQ := (gaussianMoment_cont hm.2 hv 1).tendsto.comp ht
  have hT := (gaussianMoment_cont hm.2 hv 2).tendsto.comp ht
  have h₁ : Tendsto (fun a =>
      factor p c q (gaussianMoment (m a) v 1) (gaussianMoment (m a) v 2) (δ a) (ρ a) (ε a))
      (𝓝[>] 0) (𝓝 (factor p c q (gaussianMoment m₀ v 1) (gaussianMoment m₀ v 2) 0 0 0)) := by
    unfold factor cost rem
    simp only [Function.comp_def] at hQ hT
    exact ((tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul ((tendsto_const_nhds.sub (hQ.const_mul 2)).add hT)).add
        (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hd).add
          (tendsto_const_nhds.mul hr))))).add (he.mul_const _))
  rw [factor_zero, ← atMoment_eq hm.2.le hv] at h₁
  exact h₁.eventually (gt_mem_nhds h)

end
end OddSpin.Moment
