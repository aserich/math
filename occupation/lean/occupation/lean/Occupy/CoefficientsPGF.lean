module
public import Occupy.TestLimit

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {A X : Type} {W : A → Type} {l : Filter A}
variable {p : X → ℝ} {S : ∀ a, Finset (W a)} {T : ∀ a, W a → X}
variable {f g : X → ℝ} {b : ℝ}

theorem Pass.one (hS : ∀ᶠ a in l, (S a).Nonempty) (T : ∀ a, W a → X) (h1 : HasSum p 1) :
    Pass l S T p (fun _ => 1) :=
  ⟨1,by simpa using h1, tendsto_const_nhds.congr' (hS.mono fun _ h => (av_const h 1).symm)⟩

theorem scalar_error (n k : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    |(if n = k then 1 else 0 : ℝ) -
        (t^n - ∑ j ∈ range k, (if n = j then 1 else 0 : ℝ) * t^j) * (t^k)⁻¹| ≤ t := by
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_range]
  rcases lt_trichotomy n k with h|rfl|h
  · simp [h,h.ne,ht.le]
  · simp [ht.ne',ht.le]
  rw [ite_eq_right h.ne',ite_eq_right h.not_gt,sub_zero,zero_sub,abs_neg,abs_of_pos (by positivity)]
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),← pow_succ']
  exact pow_le_pow_of_le_one ht.le ht' h

theorem Pass.coefficient (hS : ∀ᶠ a in l, (S a).Nonempty) (hp : ∀ x, 0 ≤ p x)
    (h1 : HasSum p 1) (u : X → ℕ) (g : X → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Pass l S T p (fun x => g x * t^u x)) (k : ℕ) :
    Pass l S T p (fun x => g x * if u x = k then 1 else 0) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    refine Pass.approx hp h1 (b:=1) (fun x => by split <;> simp [hg]) ?_
    intro ε hε
    let t := min 1 (ε/2)
    have ht : 0 < t := lt_min zero_lt_one (half_pos hε)
    have ht' : t ≤ 1 := min_le_left _ _
    have hq := Pass.sum (range k)
      (fun j x => (g x * if u x = j then 1 else 0) * t^j)
      (fun j hj => (ih j (mem_range.mp hj)).scale _)
    refine ⟨_,_,((h t ht.le ht').sub hq).scale (t^k)⁻¹,(Pass.one hS T h1).scale t,?_,?_⟩
    · simp [tsum_mul_right,h1.tsum_eq]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    intro x
    have H := (mul_le_mul (hg x) (scalar_error (u x) k ht ht') (abs_nonneg _) zero_le_one)
    rw [one_mul,← abs_mul,mul_sub,← mul_assoc (g x) _ ((t^k)⁻¹),
      mul_sub,mul_sum] at H
    simpa only [mul_assoc,one_mul] using H
end
end Occupy
