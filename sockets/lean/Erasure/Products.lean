module
public import Erasure.Trial

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}
variable {q t : ℕ → ℝ}
variable {X : Type} [TopologicalSpace X] {E : Eval X}
    {f : X → ℝ}
variable {D K : Rate Bool} {e : Prop}

theorem trial_noise (l : Mean E) (hf : Continuous f) (hu : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (he : e → Supports E {x | exactSign (f x)}) : TrialRule e (noise E f) (curve E f) := by
  have hb (x) : |f x| ≤ 1 := by rw [abs_of_nonneg (hu x).1];exact (hu x).2
  have hs := noise_chan l hf hb
  refine ⟨hs,wt l hf hb,fun p q r => ?_⟩
  let t := fun i => q i*rem (mag p) i
  have hr : Weight t := r.mul (Weight.rem (mag_bound p))
  obtain ⟨hc,hm⟩ := average_bill l hr hf hb
  have hl := noise_ct hf (outcome_ct p r)
  have ht : bill (fun i => q i*curve E f i) (mag p) = E (fun x => bill t (f x)) := by
    rw [hm]
    unfold bill t curve
    exact congrArg amount (funext fun _ => mul_right_comm _ _ _)
  rw [hs.out_test p (bill_ct r),ht]
  constructor
  · apply l.mono hl hc
    intro x
    rw [soft_eval p _ (hb x)]
    exact combined r (mag_bound p) (hu x)
  intro h
  apply Supports.eq (he h) l.toRules hl hc
  intro x hx
  rw [soft_eval p _ (hb x),edge_bill (show exactSign (f x) from hx)]
  exact congrArg amount (funext fun _ => mul_right_comm _ _ _)

variable {k : ℕ} {D : Fin k → Rate Bool} {z : Fin k → ℕ → ℝ}

theorem prod_weight (h : ∀ j, Weight (z j)) : Weight fun i => ∏ j, z j i := by
  induction k with
  | zero => simpa using Weight.one
  | succ k ih =>
    simp only [Fin.prod_univ_succ]
    exact (h 0).mul (ih (z := Fin.tail z) (fun j => h j.succ))

theorem trial_stack (h : ∀ j, TrialRule e (D j) (z j)) (p : Bias) (r : Weight q) :
    Falls e (av (out p (stack D)) (fun u => bill q (mag u)))
      (bill (fun i => q i * ∏ j, z j i) (mag p)) := by
  induction k generalizing p with
  | zero => simp [skip_out,av_pure,Falls]
  | succ k ih =>
    have hh : ∀ j, TrialRule e (Fin.tail D j) (Fin.tail z j) := fun j => h j.succ
    have hu := stack_chan (by norm_num : (1:ℝ) ≤ 2) (fun i => (hh i).regular)
    have hr := r.mul (prod_weight fun i => (hh i).weight)
    rw [stack_next, (h 0).regular.tower hu p (bill_ct r)]
    refine (Falls.mean (av_mean _) ((av_ct (bill_ct r)).comp hu.out_ct)
      (bill_ct hr) (fun w => ih hh w)).trans ?_
    have he (i) : q i * (∏ j, Fin.tail z j i) * z 0 i = q i * ∏ j, z j i := by
      rw [Fin.prod_univ_succ,mul_assoc,mul_comm (z 0 i)];rfl
    simpa only [he] using (h 0).test p _ hr


end
end OnePool.Erasure
