module

public import OddSpin.Twist

@[expose] public section

namespace OddSpin.Tree

noncomputable section

/-!
Explicit counts for the two-leaf induction after the derivative
histories are grouped by their retained prefix. This file checks the
arithmetic of the table, not a classification of all labeled histories.
-/

theorem coefficients {L e h : ℕ} (hh : h < e) (he : e + 2 ≤ L)
    {δ : ℝ} (hd : (L:ℝ)*δ = 1) :
    let stem := ((h:ℝ)+2)*δ + ((e-h-1:ℕ):ℝ)*δ
    let fork := ((e:ℝ)+2)*δ
    let deep := 2*((L-1-e:ℕ):ℝ)*δ
    let exceptional := ((e:ℝ)+3)*δ + ((L-2-e:ℕ):ℝ)*δ
    stem = e*δ + δ ∧
    2-fork-deep = e*δ ∧
    stem+fork+deep+2 = 4+δ ∧
    1-exceptional = -δ ∧
    1+exceptional = 2+δ := by
  dsimp only
  rw [Nat.cast_sub (show 1 ≤ e-h by omega),Nat.cast_sub hh.le,
      Nat.cast_sub (show e ≤ L-1 by omega),Nat.cast_sub (show 1 ≤ L by omega),
      Nat.cast_sub (show e ≤ L-2 by omega),Nat.cast_sub (show 2 ≤ L by omega)]
  push_cast
  constructor
  · ring
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem absolute_weight {δ : ℝ} (hp : 0 < δ) (hu : δ ≤ 1) :
    δ*(δ*(4+δ-2*δ)+2*δ*(2+δ)) = δ^2*(8+δ) ∧
    δ*(δ*(4+δ-2*δ)+2*δ*(2+δ))/δ^2 ≤ 9 := by
  constructor
  · ring
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg δ)]

theorem signed_classes {δ stem common : ℝ} (hp : 0 < δ) (h : stem = common+δ) :
    (-δ)*(-stem+common)*(-δ)/δ^2 = -δ ∧
    (-δ)*common*(-δ)/δ^2 = common ∧
    (-δ)*(-stem)*(-δ)/δ^2 = -stem := by
  rw [h]
  constructor
  · field_simp
    ring
  constructor <;> field_simp

/-- Singleton polarization from the exact first and second expectations. -/
theorem singleton {δ e b w ε : ℝ}
    (h : b-w = -δ*e^2 + ε) :
    (1+δ)*b - w = δ*(b-e^2) + ε := by linarith

/-- The non-singleton estimate, with the normalized error kept explicit.
    b = E X², w = the weighted mixed second moments, r = E f · E R⁺. -/
theorem polarized_bound {δ q b w r ρ : ℝ}
    (hd : 0 ≤ δ) (hb : b ≤ 1) (hr : -1 ≤ r)
    (h : q*b-w = -δ*r+ρ) :
    (q+δ)*b-w ≤ 2*δ+|ρ| := by
  nlinarith [mul_le_mul_of_nonneg_left hb hd, mul_le_mul_of_nonneg_left hr hd,le_abs_self ρ]

theorem square_average {ι : Type*} [Fintype ι] (c w : ι → ℝ) (b : ℝ) :
    (1/2:ℝ)*(∑ i, c i*(b-2*w i+b)) = (∑ i, c i)*b - ∑ i, c i*w i := by
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Retaining one positive-weight summand fork the root split. -/
theorem retain {ι : Type*} [Fintype ι] {c x : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hx : ∀ i, 0 ≤ x i) {B τ : ℝ}
    (hb : (1/2:ℝ)*(∑ i, c i*x i) ≤ B) {i : ι} (ht : τ ≤ c i) (ht' : 0 < τ) :
    x i ≤ 2*B/τ := by
  rw [le_div_iff₀ ht']
  have hh : c i * x i ≤ ∑ j, c j*x j :=
    Finset.single_le_sum (f := fun j => c j*x j)
      (fun j _ => mul_nonneg (hc j) (hx j)) (Finset.mem_univ _)
  nlinarith [mul_le_mul_of_nonneg_right ht (hx i)]

end
end OddSpin.Tree
