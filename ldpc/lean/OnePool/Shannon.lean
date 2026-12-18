module
public import OnePool.Rows

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]
  {P : Profile Bool Unit d m k}
  {q : Fin m → Selection.Dist T} {z : Fin m → T → ℝ}
variable {A : Type} [Fintype A] [Nonempty A] {U : Fin d → Bool → Selection.Dist A}
  {v : Fin k → Fin d} {w : Fin k → Fin m}
variable {X : Type}

variable [Fintype X]

theorem mass_log (p : Selection.Dist X) {u : X → ℝ} (hu : 0 ≤ u) :
    weighted p entropy u = -∑ i, u i * log (u i / ∑ j, u j) := by
  rw [weighted_eq p _ hu,entropy,Selection.Dist.E,mul_neg,mul_sum]
  rcases (total_nn hu).eq_or_lt with h|h
  · simp [zero_of_total hu h.symm,total]
  refine congrArg Neg.neg (sum_congr rfl fun i _ => ?_)
  rw [← mul_assoc,post_mul _ hu,post_apply _ hu h]
  rfl

omit [Nonempty A] in
def conditionalEntropy (p : Selection.Dist X) (K : X → Selection.Dist A) :=
  ∑ y, -(∑ i, (p i * K i y) * log ((p i * K i y) / (∑ j, p j * K j y)))

theorem plain_entropy (p : Selection.Dist X) (K : X → Selection.Dist A)
    (hl : Chan (kernelTest K) b) :
    remaining p (kernelTest K) = conditionalEntropy p K := by
  rw [remaining,hl.out_test _ entropy_ct,kernelTest,draw,Selection.Dist.uniform_E]
  let r : ℝ := Fintype.card A
  have hr : 0 < r := by unfold r;positivity
  have he (y : A) : (p : X → ℝ) * (fun x => r * K x y) =
      r • (fun x => p x * K x y) := by
    funext x
    exact mul_left_comm _ _ _
  rw [sum_div]
  refine sum_congr rfl fun y _ => ?_
  have hn : 0 ≤ (fun x => p x * K x y) := fun _ => mul_nonneg (p.nn _) ((K _).nn _)
  rw [he y,weighted_scale _ _ hn hr.le,mass_log _ hn]
  exact mul_div_cancel_left₀ _ hr.ne'


end
end OnePool
