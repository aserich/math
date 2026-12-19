module
public import OddSpin.Steps
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # A summable majorant independent of the depth -/

variable {n j : ℕ} {F : Observable} {T : Shape} {A : Team} {t C : ℝ}

lemma monoBy {f g : ℝ → ℝ} (ht : 0 ≤ t)
    (hd : ∀ s ∈ Set.Icc 0 t, HasDerivAt f (g s) s) (hb : ∀ s ∈ Set.Icc 0 t, 0 ≤ g s) :
    f 0 ≤ f t := by
  have hi : MonotoneOn f (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hd s (interior_subset hs)).deriv]
      exact hb s (interior_subset hs)
  exact hi ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht

lemma powerBound {f g : ℝ → ℝ} (ht : 0 ≤ t) (hz : f 0 = 0)
    (hd : ∀ s ∈ Set.Icc 0 t, HasDerivAt f (g s) s)
    (hb : ∀ s ∈ Set.Icc 0 t, |g s| ≤ C*((j:ℝ)+1)*s^j) :
    |f t| ≤ C*t^(j+1) := by
  have hp (s : ℝ) : HasDerivAt (fun r => C*r^(j+1)) (C*((j:ℝ)+1)*s^j) s := by
    convert (hasDerivAt_pow (j+1) s).const_mul C using 1
    simp [mul_assoc]
  have a := monoBy ht (g:=fun s => C*((j:ℝ)+1)*s^j-g s)
    (fun s hs => (hp s).sub (hd s hs)) (fun s hs => sub_nonneg.mpr (le_of_abs_le (hb s hs)))
  have b := monoBy ht (g:=fun s => C*((j:ℝ)+1)*s^j+g s)
    (fun s hs => (hp s).add (hd s hs)) (fun s hs => neg_le_iff_add_nonneg'.mp
      (abs_le.mp (hb s hs)).1)
  simp [hz] at a b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma stepBound (h : Good n T)
    (h₀ : 0 ≤ C) (h₁ : ∀ i ∈ Finset.range n \ A, |F n (insert i A) T| ≤ C)
    (h₂ : ∀ U, Good (n+1) U → |F (n+1) (insert n A) U| ≤ C) :
    |step F n A T| ≤ 2*n*C := by
  have hb : (↑(Finset.range n \ A).card:ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset (s:=Finset.range n)
      (t:=A))).trans_eq (Finset.card_range _)
  refine (abs_sub _ _).trans (le_trans (add_le_add
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h₁)) (h.bound h₂)) ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right hb h₀]

def cap (j n a : ℕ) : ℝ := 2^a*4^j*(n+j).choose j

lemma cap_pos (j n a : ℕ) : 0 ≤ cap j n a := by unfold cap; positivity

lemma cap_more (j n a : ℕ) : cap j n a ≤ cap j (n+1) a := by
  unfold cap
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast Nat.choose_le_choose j (show n+j ≤ n+1+j by omega)

lemma cap_succ (j n a : ℕ) :
    2*n*cap j (n+1) (a+1) ≤ cap (j+1) n a * ((j:ℝ)+1) := by
  have hh : ((n+j.succ).choose (j+1):ℝ) * (j+1:ℝ) =
      ((n+1+j).choose j:ℝ) * (n+1) := by
    norm_cast
    rw [Nat.choose_succ_right_eq,show n+j.succ = n+1+j by omega,show n+1+j-j = n+1 by omega]
  unfold cap
  rw [mul_assoc _ _ ((j:ℝ)+1),hh,pow_succ,pow_succ]
  nlinarith [show 0 ≤ (2:ℝ)^a*4^j*((n+1+j).choose j:ℝ) by positivity]

lemma cap_small (j n a : ℕ) : cap j n a ≤ (2:ℝ)^(n+a)*8^j := by
  unfold cap
  have h : ((n+j).choose j : ℝ) ≤ 2^(n+j) := by exact_mod_cast Nat.choose_le_two_pow _ _
  refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) (le_of_eq ?_)
  rw [show (8:ℝ) = 4*2 by norm_num,mul_pow,pow_add,pow_add]
  ring


end
end OddSpin.Layer
