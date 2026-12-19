module

public import RowLP.Program
public import MultiView.Integer

@[expose] public section

/-!
Use the integer codes from the existing acquisition model. Just sum the
integer bilinear terms. This is a common positive rescaling of the raw
score on decoded data. No division or rounding of tuple weights is needed.
-/

namespace RowLP.Finite
open MultiView.Many MultiView.Many.Finite
open Matrix Finset
variable {V I D : Type*} [Fintype V] [LinearOrder V] [Fintype D]

/-- Executable coefficient for the ordinary LP on integer records. -/
def rawWeight (z : Records V I D) (e : Tuple V I) : ℤ :=
  ∑ p, intRaw z e p

noncomputable section

theorem integer_eq {N : ℕ} (hN : 0 < N) (z : Records V I D) (e : Tuple V I) :
    (rawWeight z e:ℝ) = (N:ℝ)^3 * linear (decodePairs N z) (decodeRows N z) e := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  rw [mul_comm,← div_eq_iff (show (N:ℝ)^3 ≠ 0 by positivity)]
  simp only [rawWeight,Int.cast_sum,Finset.sum_div,raw_eq]
  rfl

variable (R : Edge V → Matrix D D ℝ) (Y : Coord V I D → ℝ) {m : ℕ}

theorem grid_error (hr : ∀ p d e, |R p d e| ≤ m) (hy : ∀ j, |Y j| ≤ m)
    (e : Tuple V I) :
    let N := scale V D m
    let z := encode m R Y
    |linear (decodePairs N z) (decodeRows N z) e - linear R Y e| ≤ 1/2 := by
  have hh := sum_error _ _ _ (fun p => raw_error R Y (scale_pos V D m) hr hy (entry e p))
  refine hh.trans ?_
  have hp : 0 < (scale V D m:ℝ) := by exact_mod_cast scale_pos V D m
  field_simp
  simp only [scale,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have h : 6*(Fintype.card (Edge V):ℝ)*(Fintype.card D:ℝ)^2*((m:ℝ)+1)^2 ≤
      10*((Fintype.card (Edge V):ℝ)+1)*((Fintype.card D:ℝ)+1)^2*((m:ℝ)+1)^2 := by
    gcongr <;> norm_num
  linarith only [h]

/-- Explicit integer cap, valid for all inputs including clipped outliers. -/
def limit (V D : Type*) [Fintype V] [LinearOrder V] [Fintype D] (m : ℕ) :=
  Fintype.card (Edge V) * Fintype.card D ^ 2 * (scale V D m * (m+1))^3

theorem weight_bound (m : ℕ) (e : Tuple V I) :
    |rawWeight (encode m R Y) e| ≤ (limit V D m:ℤ) := by
  let H := (scale V D m:ℝ) * ((m:ℝ)+1)
  have hn : 0 ≤ H := by unfold H; positivity
  have hb (x : ℝ) : |(code m (scale V D m) x:ℝ)| ≤ H := by
    unfold H
    exact_mod_cast code_bound m (scale_pos V D m) x
  have hs : |(rawWeight (encode m R Y) e:ℝ)| ≤ (Fintype.card (Edge V):ℝ) *
      ((Fintype.card D:ℝ)*((Fintype.card D:ℝ)*H^3)) := by
    simp only [rawWeight,intRaw,Int.cast_sum]
    apply sum_bound
    intro p
    apply sum_bound
    intro i
    apply sum_bound
    intro j
    simp only [encode,Int.cast_mul,abs_mul,pow_succ,pow_zero,one_mul]
    exact mul_le_mul (mul_le_mul (hb _) (hb _) (abs_nonneg _) hn)
      (hb _) (abs_nonneg _) (mul_nonneg hn hn)
  have ht : |(rawWeight (encode m R Y) e:ℝ)| ≤ (limit V D m:ℝ) := by
    refine hs.trans (le_of_eq ?_)
    simp only [limit,H,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one]
    ring
  exact_mod_cast ht

theorem record_bounds (m : ℕ) :
    let z := encode m R Y
    let u := (scale V D m:ℤ)*(m+1)
    (∀ p d e, |z.covariance p d e| ≤ u) ∧
    (∀ t, |z.observations t| ≤ u) ∧
    (∀ e, |rawWeight z e| ≤ (limit V D m:ℤ)) :=
  ⟨fun _ _ _ => code_bound _ (scale_pos _ _ _) _,fun _ => code_bound _ (scale_pos _ _ _) _,
    weight_bound R Y m⟩

variable [Fintype I] [DecidableEq I]

theorem solves_of_grid {σ : Orders V I} {a : V}
    (win : Wins a σ (linear (entries m (scale V D m) R) (data m (scale V D m) Y))) :
    Program.Solves a σ (rawWeight (encode m R Y)) := by
  have hp := scale_pos V D m
  exact Program.solves_scaled (t := (scale V D m:ℝ)^3) (by positivity)
    (fun e => integer_eq hp (encode m R Y) e) win

end
end RowLP.Finite
