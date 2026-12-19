module

public import RowLP.Contrast
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-! Finite supporting lines for the Gaussian tests. A fractional cover
may have a noninteger total mass of blocks. -/

namespace RowLP
open Transfer
open Finset hiding diag
open MultiView.Many
noncomputable section

def revGrid {m : ℕ} (N : ℕ) (j : Fin (m+1)) : ℝ :=
  if N ≤ j.val then -(N:ℝ)/j.val else 0

theorem revGrid_le {m : ℕ} (N : ℕ) (j : Fin (m+1)) : |revGrid N j| ≤ 1 := by
  unfold revGrid
  split
  · next h =>
    by_cases hj : j.val = 0
    · simp [hj]
    have hp : (0:ℝ) < j.val := by exact_mod_cast Nat.pos_of_ne_zero hj
    rw [abs_div,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos hp,div_le_iff₀ hp,one_mul]
    exact_mod_cast h
  · simp

def dropCost (K N : ℕ) (A s : ℝ) :=
  univ.sup' univ_nonempty (fun j : Fin (K*N+1) => piece (s-A) A (revGrid N j))

theorem drop_nn (K N : ℕ) (A s : ℝ) : 0 ≤ dropCost K N A s := by
  rw [dropCost,le_sup'_iff]
  exact ⟨0,mem_univ _,by simp [piece,revGrid]⟩

theorem grid_point {K N : ℕ} (hK : 1 ≤ K) (hn : 0 < N) {x y : ℝ}
    (hx : 0 ≤ x) (hl : x ≤ y) (hu : y ≤ (K:ℝ)*x) :
    ∃ q : ℝ, 1 ≤ q ∧ y ≤ q*x ∧ q*x ≤ y + (1/(N:ℝ))*x ∧
      ∃ j : Fin (K*N+1), revGrid N j = -1/q := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have he : ∃ t : ℝ, 1 ≤ t ∧ t ≤ K ∧ y = t*x := by
    by_cases hz : x = 0
    · rw [hz,mul_zero] at hu
      exact ⟨1,le_rfl,by exact_mod_cast hK,by linarith⟩
    · have hx' := lt_of_le_of_ne hx (Ne.symm hz)
      exact ⟨y/x,(le_div_iff₀ hx').mpr (by simpa using hl),(div_le_iff₀ hx').mpr hu,
        (div_mul_cancel₀ _ hz).symm⟩
  obtain ⟨t,ht,ht',rfl⟩ := he
  let j := ⌈t * (N:ℝ)⌉₊
  have h1 : t * N ≤ (j:ℝ) := Nat.le_ceil _
  have h2 : (j:ℝ) < t * N + 1 := Nat.ceil_lt_add_one (mul_nonneg (by linarith) hp.le)
  have hj : N ≤ j := by
    have : (N:ℝ) ≤ j := by linarith only [h1,mul_le_mul_of_nonneg_right ht hp.le]
    exact_mod_cast this
  have hj' : j ≤ K*N := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right ht' hp.le
  let q := (j:ℝ)/N
  have htq : t ≤ q := (le_div_iff₀ hp).mpr h1
  have hqt : q ≤ t + 1/N := by
    rw [show q = (j:ℝ)/N from rfl,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    exact h2.le
  refine ⟨q,ht.trans htq,mul_le_mul_of_nonneg_right htq hx,?_,⟨j,Nat.lt_succ_of_le hj'⟩,?_⟩
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hqt hx
  · change (if N ≤ j then -(N:ℝ)/j else 0) = -1 / ((j:ℝ)/N)
    rw [ite_eq_left hj,div_div_eq_mul_div,neg_one_mul]

theorem line_lower {K N : ℕ} {q : ℝ} (hq : 1 ≤ q)
    (hj : ∃ j : Fin (K*N+1), revGrid N j = -1/q) (A s : ℝ) :
    ((q-1)/(2*q))*A - q*dropCost K N A s ≤ s-A/2 := by
  obtain ⟨j,hj⟩ := hj
  have hq' : 0 < q := by linarith
  have h : piece (s-A) A (-1/q) ≤ dropCost K N A s := by
    rw [← hj]
    exact le_sup' (fun i : Fin (K*N+1) => piece (s-A) A (revGrid N i)) (mem_univ j)
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left h hq'.le) _) (le_of_eq ?_)
  unfold piece
  field_simp
  ring

theorem line_upper {K N k : ℕ} (hk : 2 ≤ k) (hu : k ≤ K) (hn : 0 < N)
    (A s : ℝ) :
    s-A/2 + (1/(2*(k:ℝ)))*A ≤ factor k * score (K*N) A s := by
  let j : Fin (K*N+1) := ⟨k,Nat.lt_succ_of_le (hu.trans (Nat.le_mul_of_pos_right _ hn))⟩
  have h : piece s A (fwd j) ≤ score (K*N) A s :=
    le_sup' (fun i : Fin (K*N+1) => piece s A (fwd i)) (mem_univ j)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (factor_properties hk).1)
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hm : 0 < (k:ℝ)-1 := by linarith
  simp only [j,fwd,hk,ite_true,piece,factor]
  field_simp
  ring

end
end RowLP
