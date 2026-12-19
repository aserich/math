module

public import Capacity.Atomic

/-! Reliability of finite binary-input experiments without symmetry assumptions. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

namespace FD

theorem square_mean {A : Type} [Fintype A] (p : FD A) (f : A → ℝ) :
    (p.E f)^2 ≤ p.E (fun a ↦ (f a)^2) := by
  have h := p.nonneg (fun a ↦ sq_nonneg (f a - p.E f))
  simp only [sub_sq,add,sub,mul_right,mul_left,const] at h
  linarith

end FD

namespace Ch

def Z (x : BC) := ∑ b, √(x.law 0 b) * √(x.law 1 b)
theorem Z_range (x : BC) : x.Z ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · simpa only [FD.one,Real.sqrt_one,mul_one,Z] using
      sum_sqrt_mul_sqrt_le univ (x.law 0).nn (x.law 1).nn

theorem Z_post (x : BC) :
    x.Z = x.observed.E (fun y ↦ √(1 - (x.bias y:ℝ)^2)) := by
  refine Fintype.sum_congr _ _ fun y ↦ ?_
  dsimp only
  have h := x.observed.nn y
  rw [← Real.sqrt_mul ((x.law 0).nn _), x.unnorm, x.unnorm 1,
      show 1-(x.bias y:ℝ)^2=4*x.posterior y 0*x.posterior y 1 from (x.posterior y).mag_id]
  have he : 2 * x.observed y * x.posterior y 0 * (2 * x.observed y * x.posterior y 1) =
      (x.observed y)^2 * (4*x.posterior y 0*x.posterior y 1) := by ring
  rw [he, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h]

theorem Z_entropy (x : BC) : x.Z^2 ≤ x.residual fair := by
  rw [Z_post]
  refine (FD.square_mean _ _).trans ?_
  rw [residual_post]
  refine FD.mono _ fun y ↦ ?_
  rw [Real.sq_sqrt (sub_nonneg.mpr (sq_bound (x.bias y))), FD.bin_ent]
  have h := coeff_sum.mul_right (1-(x.bias y:ℝ)^2)
  rw [one_mul] at h
  refine hasSum_le ?_ h (entropy_series (x.bias y).property)
  intro i
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (pow_le_of_le_one (sq_nonneg _) (sq_bound _) (Nat.succ_ne_zero i)) _) (coeff_pos _).le

theorem Z_anti {x y : BC} (h : x ≤ y) : y.Z ≤ x.Z := by
  obtain ⟨k,hk⟩ := h
  have hi (a : y.Y) : √(y.law 0 a)*√(y.law 1 a) =
      ∑ b, √(y.law 0 a * k a b) * √(y.law 1 a * k a b) := by
    conv_lhs => rw [← mul_one (√(y.law 0 a)*√(y.law 1 a)),← (k a).one,Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun b ↦ ?_
    rw [Real.sqrt_mul ((y.law 0).nn a), Real.sqrt_mul ((y.law 1).nn a),
       mul_mul_mul_comm (√(y.law 0 a)) (√(k a b)), ← sq,Real.sq_sqrt ((k a).nn b)]
  rw [Z,Z]
  simp_rw [hi]
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  rw [hk,hk]
  exact sum_sqrt_mul_sqrt_le univ
    (fun a ↦ mul_nonneg ((y.law 0).nn a) ((k a).nn b))
    (fun a ↦ mul_nonneg ((y.law 1).nn a) ((k a).nn b))

theorem Z_pair (x y : BC) : (x.pair y).Z = x.Z*y.Z := by
  change (∑ z : x.Y × y.Y, √(x.law 0 z.1 * y.law 0 z.2)*√(x.law 1 z.1 * y.law 1 z.2)) =
    (∑ a, √(x.law 0 a)*√(x.law 1 a)) * (∑ b, √(y.law 0 b)*√(y.law 1 b))
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Fintype.sum_congr
  intro a
  rw [Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun b ↦ by
    rw [Real.sqrt_mul ((x.law 0).nn _), Real.sqrt_mul ((x.law 1).nn _),mul_mul_mul_comm]

variable {I : Type} [Fintype I]

theorem Z_all [DecidableEq I] (x : I → BC) :
    (all x).Z = ∏ i,(x i).Z := by
  change (∑ z : (i : I) → (x i).Y, √(∏ i,(x i).law 0 (z i)) * √(∏ i,(x i).law 1 (z i))) =
    ∏ i, ∑ y, √((x i).law 0 y)*√((x i).law 1 y)
  rw [Fintype.prod_sum (fun i y ↦ √((x i).law 0 y)*√((x i).law 1 y))]
  apply Fintype.sum_congr
  intro z
  rw [Real.sqrt_prod _ (fun i _ ↦ ((x i).law 0).nn _),
    Real.sqrt_prod _ (fun i _ ↦ ((x i).law 1).nn _), prod_mul_distrib]

theorem Z_mix (p : FD I) (x : I → BC) :
    (mix p x).Z = p.E fun i ↦ (x i).Z := by
  change (∑ z : Σ i,(x i).Y,
    √(p z.1*(x z.1).law 0 z.2)*√(p z.1*(x z.1).law 1 z.2)) = _
  rw [Fintype.sum_sigma,FD.E]
  apply Fintype.sum_congr
  intro i
  rw [Z,Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun b ↦ ?_
  rw [Real.sqrt_mul (p.nn _),Real.sqrt_mul (p.nn _),mul_mul_mul_comm,← sq,
    Real.sq_sqrt (p.nn _)]

@[simp] theorem Z_full : (full B₂).Z = 0 := by
  change (∑ b : B₂, √(FD.pure (0:B₂) b)*√(FD.pure (1:B₂) b)) = 0
  simp [Fin.sum_univ_two,B₂]

@[simp] theorem Z_null : (null B₂).Z = 1 := by
  change (∑ b : Unit, √(FD.pure () b)*√(FD.pure () b)) = 1
  simp

/-- A fixed tie rule. The bit value is one only on a strict likelihood advantage. -/
def decideBit (m : B₂ → ℝ) : B₂ := if m 0 < m 1 then 1 else 0

def mistake (x : BC) : ℝ :=
  fair.E fun b ↦ (x.law b).E fun y ↦ if decideBit (fun i ↦ x.law i y) ≠ b then 1 else 0

theorem mistake_bound (x : BC) : x.mistake ≤ x.Z/2 := by
  rw [mistake,FD.fair_E,Z]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [FD.E,FD.E,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have hx := (x.law 0).nn y
  have hy := (x.law 1).nn y
  rw [← Real.sqrt_mul hx]
  unfold decideBit
  by_cases h : x.law 0 y < x.law 1 y
  · simp only [ite_eq_left h,ne_eq,one_ne_zero,not_false_eq_true,
      not_true_eq_false,ite_false,ite_true,mul_one,mul_zero,add_zero]
    exact Real.le_sqrt_of_sq_le (by nlinarith only [mul_le_mul_of_nonneg_left h.le hx])
  · simp only [ite_eq_right h,ne_eq,zero_ne_one,not_false_eq_true,not_true_eq_false,
      ite_false,ite_true,mul_one,mul_zero,zero_add]
    exact Real.le_sqrt_of_sq_le (by nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_gt h) hy])

end Ch
end
end Capacity

