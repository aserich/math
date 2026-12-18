module
public import Bethe.Law

@[expose] public section
namespace Bethe.Regret
noncomputable section
open Finset Real
open scoped Classical


variable {X : Type} [Fintype X]

def part (r : X → ℝ) (a : X) := max (r a) 0
def total (r : X → ℝ) := ∑ a, part r a
def potential (r : X → ℝ) := ∑ a, (part r a)^2

omit [Fintype X] in
theorem nn (r : X → ℝ) (a : X) : 0 ≤ part r a := le_max_right _ _
omit [Fintype X] in
theorem part_le (r : X → ℝ) (a : X) : r a ≤ part r a := le_max_left _ _

theorem perturbed (x h : ℝ) :
    (max (x+h) 0)^2 ≤ (max x 0)^2 + 2*max x 0*h + h^2 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
    rcases le_total (x+h) 0 with h'|h'
    · rw [max_eq_right h']; nlinarith only [sq_nonneg (x+h)]
    rw [max_eq_left h'];exact le_of_eq (by ring)
  rw [max_eq_right (le_of_not_ge hx)]
  rcases le_total (x+h) 0 with h'|h'
  · rw [max_eq_right h'];nlinarith only [sq_nonneg h]
  rw [max_eq_left h'];nlinarith only [h',lt_of_not_ge hx]

variable [Nonempty X]

def play (r : X → ℝ) : Dist X :=
  if h : total r = 0 then Dist.uniform X
  else ⟨fun a => part r a / total r,
    fun a => div_nonneg (nn _ _) (sum_nonneg fun b _ => nn _ b),
    by rw [← Finset.sum_div];exact div_self h⟩

def gain (r y : X → ℝ) := (play r).E y
def update (r y : X → ℝ) (a : X) := r a + (y a - gain r y)

theorem center (r y : X → ℝ) :
    ∑ a, part r a * (y a - gain r y) = 0 := by
  by_cases h : total r = 0
  · apply sum_eq_zero
    intro a _
    have hp : part r a ≤ 0 := (single_le_sum (f:=part r) (fun i _ => nn r i) (mem_univ a)).trans_eq h
    rw [hp.antisymm (nn _ _),zero_mul]
  have hh : gain r y = (∑ a, part r a * y a) / total r := by
    simp only [gain,Dist.E,play,dite_eq_right h,div_mul_eq_mul_div,Finset.sum_div]
  simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul]
  rw [hh,show ∑ a, part r a = total r from rfl,mul_div_cancel₀ _ h,sub_self]

theorem growth (r y : X → ℝ) {C : ℝ} (hy : ∀ a, |y a| ≤ C) :
    potential (update r y) ≤ potential r + (Fintype.card X:ℝ) * (2*C)^2 := by
  have hh : |gain r y| ≤ C := (play r).abs_bound hy
  have hl (a : X) : (part (update r y) a)^2 ≤
      (part r a)^2 + 2*(part r a * (y a-gain r y)) + (2*C)^2 := by
    refine (perturbed _ _).trans ?_
    rw [mul_assoc 2]
    exact add_le_add le_rfl (sq_le_sq.mpr ((abs_sub _ _).trans
      ((add_le_add (hy a) hh).trans (by rw [← two_mul];exact le_abs_self _))))
  have ht := sum_le_sum (s:=univ) fun a _ => hl a
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,center,mul_zero,add_zero,sum_const,
      card_univ,nsmul_eq_mul] at ht
  exact ht

theorem bound (r y : ℕ → X → ℝ) (h0 : ∀ a, r 0 a = 0)
    (hr : ∀ n, r (n+1) = update (r n) (y n)) {C : ℝ} (hy : ∀ n a, |y n a| ≤ C)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    (h : (Fintype.card X:ℝ) * (2*C)^2 ≤ N*ε^2) (a : X) :
    ∑ n ∈ range N, y n a ≤ (∑ n ∈ range N, gain (r n) (y n)) + N*ε := by
  have hp (k : ℕ) : potential (r k) ≤ k * ((Fintype.card X:ℝ) * (2*C)^2) := by
    induction k with
    | zero => simp [potential,part,h0]
    | succ k ih =>
      rw [hr,Nat.cast_succ,add_mul,one_mul]
      exact (growth _ _ (hy k)).trans (add_le_add_left ih _)
  have he (k : ℕ) : r k a = (∑ n ∈ range k, y n a) - ∑ n ∈ range k, gain (r n) (y n) := by
    induction k with
    | zero => simp [h0]
    | succ k ih => rw [hr,update,ih,sum_range_succ,sum_range_succ];ring
  rw [add_comm,← sub_le_iff_le_add,← he N]
  apply (part_le _ _).trans
  apply le_of_sq_le_sq _ (by positivity)
  have ha : (part (r N) a)^2 ≤ potential (r N) :=
    single_le_sum (f:=fun i => (part (r N) i)^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  exact (ha.trans (hp N)).trans ((mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg N)).trans_eq (by ring))

end
end Bethe.Regret
