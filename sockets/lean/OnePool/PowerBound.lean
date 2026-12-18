module
public import OnePool.Powers

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]

/-- The derivative of the zeroth power vanishes, with truncated natural
    subtraction in the exponent. -/
theorem power_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (n:ℝ)* (b*a^(n-1)) ≤ b^n + ((n:ℝ)-1)*a^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : 0 ≤ (b-a)*(b^n-a^n) := by
      rcases le_total a b with h|h
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ ha h n))
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (pow_le_pow_left₀ hb h n))
    have he : a * (n * (b*a^(n-1))) = (n:ℝ) * (b*a^n) := by
      cases n with
      | zero => simp
      | succ n => rw [Nat.add_sub_cancel,pow_succ];ring
    have hu := mul_le_mul_of_nonneg_left ih ha
    rw [he] at hu
    rw [Nat.add_sub_cancel,pow_succ,pow_succ,Nat.cast_succ]
    linarith

theorem updated_product (I : Finset (Fin k)) (x y : Belief) (n : ℕ) (j : Fin k) :
    (∏ i ∈ I, moment (Function.update (fun _ => x) j y i) n) =
      if j ∈ I then moment y n * (moment x n)^(I.card-1) else (moment x n)^I.card := by
  by_cases h : j ∈ I
  · rw [ite_eq_left h,← mul_prod_erase _ _ h,Function.update_self]
    have he : (∏ i ∈ I.erase j, moment (Function.update (fun _ => x) j y i) n) =
        ∏ _i ∈ I.erase j, moment x n :=
      prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [he,prod_const,card_erase_of_mem h]
  rw [ite_eq_right h,← prod_const]
  exact prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (show i ≠ j from fun e => h (e ▸ hi))]

theorem term_bound (I : Finset (Fin k)) (x y : Belief) (n : ℕ) :
    (∑ j, ∏ i ∈ I, moment (Function.update (fun _ => x) j y i) n) ≤
      (∏ _i ∈ I, moment y n) + ((k:ℝ)-1)*(∏ _i ∈ I, moment x n) := by
  simp only [updated_product,prod_const]
  rw [sum_ite,filter_mem_eq_inter,univ_inter,
    show (univ.filter fun i => i ∉ I) = Iᶜ by ext; simp,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have h := power_bound _ _ (moment_nn x n) (moment_nn y n) I.card
  rw [eq_sub_of_add_eq' (sizes I)]
  linarith


end
end OnePool
