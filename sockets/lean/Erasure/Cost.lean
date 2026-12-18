module
public import Erasure.Weighted
public import OnePool.BinaryEntropy

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}
variable {q t : ℕ → ℝ}

def amount (q : ℕ → ℝ) : ℝ := ∑' i, coeff i*q i

def bill (q : ℕ → ℝ) (x : ℝ) := amount fun i => q i * rem x i

theorem Weight.sum (r : Weight q) : HasSum (fun i => coeff i*q i) (amount q) := by
  apply Summable.hasSum
  refine coeff_sum.of_norm_bounded fun i => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (coeff_pos i).le (r.unit i).1)]
  exact mul_le_of_le_one_right (coeff_pos i).le (r.unit i).2

theorem bill_sum (r : Weight q) (hx : |x| ≤ 1) :
    HasSum (fun i => coeff i*q i*rem x i) (bill q x) := by
  simpa only [bill,mul_assoc] using (r.mul (Weight.rem hx)).sum

theorem amount_unit : HasSum coeff (log 2) := by
  have he := series (show |(1:ℝ)| ≤ 1 by norm_num)
  simpa [mon,divFair,phi,show (1:ℝ)+1=2 by norm_num,sub_eq_add_neg,add_assoc] using he

theorem bill_full (hx : |x| ≤ 1) :
    bill (fun _ => 1) x = log 2-divFair x := by
  refine (bill_sum Weight.one hx).unique ((amount_unit.sub (series hx)).congr_fun fun i => ?_)
  rw [rem]
  ring

theorem rem_neg (x : ℝ) : rem (-x) = rem x := by
  funext n
  simp [rem,mon,pow_mul]

@[simp] theorem bill_neg (q : ℕ → ℝ) (x : ℝ) : bill q (-x) = bill q x := by
  simp [bill,rem_neg]

@[simp] theorem bill_zero (q : ℕ → ℝ) : bill q 0 = amount q := by
  simp [bill,show rem 0 = fun _ => 1 by funext i;simp [rem,mon]]

@[simp] theorem bill_one (q : ℕ → ℝ) : bill q 1 = 0 := by
  simp [bill,amount,rem,mon]

def combine (q : ℕ → ℝ) (a b : ℝ) :=
  (1+a*b)/2 * bill q (plus a b) + (1-a*b)/2 * bill q (minus a b)

theorem combined_ordered (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) (r : Weight q) :
    combine q y x ≤ amount (fun i => q i * rem y i * rem x i) := by
  obtain ⟨_,_,hm,hM,hp,hP⟩ := ranges hx h hy
  have ha := abs_le.mpr (show -1 ≤ x ∧ x ≤ 1 from ⟨by linarith,h.trans hy⟩)
  have hb := abs_le.mpr (show -1 ≤ y ∧ y ≤ 1 from ⟨by linarith,hy⟩)
  have hd := bill_sum r (show |minus y x| ≤ 1 by rw [abs_of_nonneg hm]; exact hM.trans hy)
  have he := bill_sum r (show |plus y x| ≤ 1 by rw [abs_of_nonneg ((hx.trans h).trans hp)];exact hP)
  have hf := ((he.mul_left ((1+y*x)/2)).add (hd.mul_left ((1-y*x)/2))).sub
    (((r.mul (Weight.rem hb)).mul (Weight.rem ha)).sum)
  refine sub_nonpos.mp (tilt_nonpos hx h hy r (hf.congr_fun fun i => ?_))
  rw [← deficit]
  ring


theorem combined (r : Weight q) (hx : |x| ≤ 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    combine q x y ≤ amount (fun i => q i * rem x i * rem y i) := by
  have ha : combine q |x| y = combine q x y ∧ rem |x| = rem x := by
    rcases abs_cases x with h|h
    · simp [h.1]
    have h₁ : plus (-x) y = - minus x y := by unfold plus minus; rw [neg_mul,← sub_eq_add_neg,← neg_div];congr 1;ring
    have h₂ : minus (-x) y = - plus x y := by unfold plus minus; rw [neg_mul,sub_neg_eq_add,← neg_div];congr 1;ring
    rw [h.1,combine,h₁,h₂,bill_neg,bill_neg,neg_mul,sub_neg_eq_add,← sub_eq_add_neg,rem_neg]
    exact ⟨add_comm _ _,rfl⟩
  rw [← ha.1,← ha.2]
  rcases le_total y |x| with h|h
  · exact combined_ordered hy.1 h hx r
  have he : combine q |x| y = combine q y |x| := by
    have h₁ : plus |x| y = plus y |x| := by rw [plus,add_comm |x|,mul_comm]; rfl
    have h₂ : minus |x| y = -minus y |x| := by rw [minus,minus,← neg_div,neg_sub,mul_comm]
    rw [combine,h₁,h₂,bill_neg,mul_comm |x| y];rfl
  rw [he]
  simpa only [mul_right_comm (q _) (rem y _)] using combined_ordered (abs_nonneg x) h hy.2 r

end
end OnePool.Erasure
