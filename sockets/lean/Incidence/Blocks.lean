module
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Selection.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
noncomputable section
namespace Codes.Pools
variable {n : ℕ}


theorem binProd (a b k l : ℕ) :
    a.choose k * b.choose l ≤ (a+b).choose (k+l) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f:=fun v : ℕ × ℕ => a.choose v.1 * b.choose v.2)
    (fun _ _ => Nat.zero_le _) (show (k,l) ∈ antidiagonal (k+l) by simp)

theorem triple (n j : ℕ) : n.choose j ^ 3 ≤ (3*n).choose (3*j) := by
  rw [pow_succ,sq,show 3*n = n+n+n by omega,show 3*j = j+j+j by omega]
  exact (Nat.mul_le_mul_right _ (binProd n n j j)).trans (binProd _ _ _ _)

def allowance (n : ℕ) := (n:ℝ)⁻¹ + ((n:ℝ)/2) / (n.choose 2:ℝ)

theorem interior {j : ℕ} (hj : 2 ≤ j) (hm : j+2 ≤ n) : n.choose 2 ≤ n.choose j := by
  have h (u : ℕ) (hu : 2 ≤ u) (hv : u ≤ n/2) : n.choose 2 ≤ n.choose u := by
    induction u,hu using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases hh : j ≤ n/2
  · exact h _ hj hh
  rw [← Nat.choose_symm (show j ≤ n by omega)]
  exact h _ (by omega) (by omega)

theorem middle_cost (hn : 4 ≤ n) :
    (∑ j ∈ range (n+1), (n.choose j : ℝ)⁻¹) ≤ 2 + 2 * allowance n := by
  let f (j : ℕ) := (n.choose j : ℝ)⁻¹
  have h2 : (0:ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos (by omega)
  have he (j) (hj : j ∈ range (n+1)) :
      f j ≤ ((if j = 0 then 1 else 0) + (if j = n then 1 else 0)) +
      ((if j = 1 then (n:ℝ)⁻¹ else 0) + (if j = n-1 then (n:ℝ)⁻¹ else 0)) +
      (if j < n then (n.choose 2:ℝ)⁻¹ else 0) := by
    have hu := mem_range.mp hj
    by_cases h : j = 0 ∨ j = n ∨ j = 1 ∨ j = n-1
    · rcases h with h|h|h|h <;> subst j
      · simp [f,show 0 < n by omega,show 0 ≠ n by omega,show 0 ≠ n-1 by omega,
          (inv_pos.mpr h2).le]
      · simp [f,show n ≠ 0 by omega,show n ≠ 1 by omega,show n ≠ n-1 by omega]
      · simp [f,show 1 < n by omega,show 1 ≠ n by omega,show 1 ≠ n-1 by omega,
          (inv_pos.mpr h2).le]
      · simp [f,Nat.choose_symm (show 1 ≤ n by omega),show n-1 ≠ 0 by omega,
          show n-1 ≠ 1 by omega,show n-1 < n by omega,show n-1 ≠ n by omega,
          (inv_pos.mpr h2).le]
    · have h0 : j ≠ 0 := by omega
      have h1 : j ≠ 1 := by omega
      have ht : j < n := by omega
      have hs : j ≠ n-1 := by omega
      simp only [h0,h1,ht.ne,hs,ht,ite_false,ite_true,zero_add]
      exact inv_anti₀ h2 (by exact_mod_cast interior (n:=n) (j:=j) (by omega) (by omega))
  refine (sum_le_sum he).trans ?_
  have h0 : 1 < n + 1 := by omega
  have h1 : n-1 < n+1 := by omega
  have hf : (range (n+1)).filter (· < n) = range n := by ext; simp;omega
  simp [sum_add_distrib,h0,h1,← sum_filter,hf,allowance,div_eq_mul_inv]
  linarith


theorem allowance_le (hn : 4 ≤ n) : allowance n ≤ 3 / n := by
  have he : (n.choose 2:ℝ)*2 = n*((n:ℝ)-1) := by
    have hh := Nat.choose_succ_right_eq n 1
    rw [Nat.choose_one_right] at hh
    simpa [Nat.cast_sub (show 1 ≤ n by omega)] using congrArg (Nat.cast (R:=ℝ)) hh
  have hc : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (0:ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos (by omega)
  have h0 : 0 < (n:ℝ) := by linarith
  rw [allowance]
  field_simp
  nlinarith
end Codes.Pools
