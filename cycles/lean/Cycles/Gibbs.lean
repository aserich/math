module
public import Cycles.Law

@[expose] public section
namespace Cycles
noncomputable section
open Finset Real

variable {X : Type} [Fintype X]

def Dist.H (p : Dist X) : ℝ := ∑ x, negMulLog (p x)

theorem Dist.H_eq (p : Dist X) : p.H = p.E (fun x => -log (p x)) := by
  simp [Dist.H, Dist.E, negMulLog]

theorem Dist.H_nonneg (p : Dist X) : 0 ≤ p.H :=
  sum_nonneg fun x _ => negMulLog_nonneg (p.nn x) (p.le x)

theorem Dist.neg (p : Dist X) (f : X → ℝ) :
    p.E (fun x => -f x) = -p.E f := by simp [E]

theorem Dist.cross (p r : Dist X) (hr : ∀ x, 0 < r x) :
    p.H ≤ p.E (fun x => -log (r x)) := by
  suffices p.H ≤ p.E (fun x => -log (r x)) + (∑ x, r x) - ∑ x, p x by
    simpa using this
  unfold Dist.H Dist.E
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rcases (p.nn x).eq_or_lt with h|h
  · simp [← h, negMulLog, (hr x).le]
  have ht := log_le_sub_one_of_pos (div_pos (hr x) h)
  rw [log_div (hr x).ne' h.ne'] at ht
  have hh := mul_le_mul_of_nonneg_right ht h.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at hh
  unfold negMulLog
  linarith

def partition (H : X → ℝ) : ℝ := ∑ x, exp (H x)

variable [Nonempty X]

theorem partition_pos (H : X → ℝ) : 0 < partition H :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

def gibbs (H : X → ℝ) : Dist X :=
  ⟨fun x => exp (H x) / partition H,
    fun _ => (div_pos (exp_pos _) (partition_pos H)).le, by
    rw [← Finset.sum_div]; exact div_self (partition_pos H).ne'⟩

theorem gibbs_pos (H : X → ℝ) (x : X) : 0 < gibbs H x :=
  div_pos (exp_pos _) (partition_pos H)

theorem gibbs_log (H : X → ℝ) (x : X) :
    -log (gibbs H x) = log (partition H) - H x := by
  change -log (exp _ / _) = _
  rw [log_div (exp_pos _).ne' (partition_pos H).ne', log_exp]
  ring

theorem gibbs_entropy (H : X → ℝ) :
    (gibbs H).H + (gibbs H).E H = log (partition H) := by
  rw [Dist.H_eq]
  simp_rw [gibbs_log H]
  rw [Dist.sub, Dist.const, sub_add_cancel]

theorem variational (H : X → ℝ) (p : Dist X) :
    p.H + p.E H ≤ log (partition H) := by
  have h := p.cross (gibbs H) (gibbs_pos H)
  simp_rw [gibbs_log H] at h
  rw [Dist.sub, Dist.const] at h
  exact le_sub_iff_add_le.mp h

/-- The finite tangent inequality at any log activity, without smoothness assumptions. -/
theorem tangent (H K : X → ℝ) (t s : ℝ) :
    log (partition (fun x => H x + t * K x)) +
      (s-t) * (gibbs (fun x => H x + t * K x)).E K ≤
        log (partition (fun x => H x + s * K x)) := by
  let p := gibbs (fun x => H x + t * K x)
  have h : p.H + p.E (fun x => H x + t * K x) = _ :=
    gibbs_entropy (fun x => H x + t * K x)
  have g := variational (fun x => H x + s * K x) p
  rw [← h, Dist.add, Dist.left]
  rw [Dist.add, Dist.left] at g
  change p.H + (p.E H + t * p.E K) + (s - t) * p.E K ≤ _
  linarith

end
end Cycles
