module
public import Erasure.Uniform
public import OnePool.Statement

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}
variable {q t : ℕ → ℝ}

theorem mag_eq (p : Bias) : mag p = p false - p true := by
  simp [mag,Selection.Dist.E,bit,sub_eq_add_neg,add_comm]

@[simp] theorem mag_fair : mag fair = 0 := by norm_num [mag,fair_E,bit]

theorem entropy_bit (p : Bias) : entropy p = bill (fun _ => 1) (mag p) := by
  have ht := p.one
  rw [Fintype.sum_bool] at ht
  rw [bill_full (mag_bound p),← fair_identity,mag_eq,
    show (1+(p false-p true))/2 = p false by linarith,
    entropy,hNat,show 1-p false=p true by linarith,Selection.Dist.E,Fintype.sum_bool]
  ring

def outcome (p : Bias) (q : ℕ → ℝ) (v : Bool → ℝ) :=
  weighted p (fun u => bill q (mag u)) ((p : Bool → ℝ)*v)

theorem outcome_ct (p : Bias) (r : Weight q) : Continuous (outcome p q) :=
  wt_ct p p (bill_ct r)

theorem update_soft (p : Bias) (q : ℕ → ℝ) (hy : |y| ≤ 1) :
    outcome p q (fun c => 1+bit c*y) = (1+mag p*y) * bill q (plus (mag p) y) := by
  let u := (p : Bool → ℝ)*(fun c => 1+bit c*y)
  have hu : 0 ≤ u := by
    refine mul_nonneg p.nn fun c => ?_
    cases c <;> simp [bit] <;> linarith [(abs_le.mp hy).1,(abs_le.mp hy).2]
  have ht := p.one
  rw [Fintype.sum_bool] at ht
  have he : total u = 1+mag p*y := by
    simp [total,u,bit,mag_eq];linarith
  have hf : u false - u true = mag p + y := by
    simp [u,bit,mag_eq];linarith [congrArg (· * y) ht]
  rw [outcome,weighted_eq p _ hu,← he]
  rcases (total_nn hu).eq_or_lt with hz|hz
  · rw [← hz,zero_mul,zero_mul]
  have hm : mag (posterior p u) = plus (mag p) y := by
    rw [mag_eq,post_apply p hu hz,post_apply p hu hz,← sub_div,hf,he]; rfl
  rw [hm]

theorem soft_eval (p : Bias) (q : ℕ → ℝ) (hy : |y| ≤ 1) :
    soft y (outcome p q) = combine q (mag p) y := by
  rw [soft,fair_E]
  have hn := update_soft p q (show |-y| ≤ 1 by simpa)
  simp only [show bit true = -1 from rfl,show bit false = 1 from rfl,neg_one_mul,one_mul,
    show (fun c => 1+ -(bit c*y)) = (fun c => 1+bit c*(-y)) from
      funext fun _ => by rw [mul_neg]]
  rw [hn,update_soft p q hy]
  simp only [combine,plus,minus,mul_neg,← sub_eq_add_neg]
  ring


end
end OnePool.Erasure
