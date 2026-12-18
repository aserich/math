module
public import Erasure.Products

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}
variable {q t : ℕ → ℝ}
variable {ε : ℝ} {e : Prop} {k : ℕ} {D : Fin k → Rate Bool} {z : Fin k → ℕ → ℝ}

abbrev Probability := Set.Icc (0:ℝ) 1

/-- BEC. The erased output is none, and the other output is the true input. -/
def bec (h : ε ∈ Probability) (x : Bool) : Selection.Dist (Option Bool) :=
  ⟨fun y => if y = none then ε else if y = some x then 1-ε else 0,
    fun y => by dsimp only;split_ifs <;> linarith [h.1,h.2],
    by cases x <;> simp [Fintype.sum_option]⟩

theorem bec_sym (h : ε ∈ Probability) :
    ∃ σ : Equiv.Perm (Option Bool), ∀ x y, bec h (!x) y = bec h x (σ y) := by
  refine ⟨Equiv.swap (some true) (some false), fun x y => ?_⟩
  rcases y with _|u
  · rfl
  cases u <;> cases x <;> rfl

theorem bec_eval (h : ε ∈ Probability) (x : Bool) (y : Option Bool) :
    bec h x y = if y = none then ε else if y = some x then 1-ε else 0 := rfl

theorem fair_eval (x : Bool) : fair x = 1/2 := by
  change (Fintype.card Bool:ℝ)⁻¹ = _
  rw [Fintype.card_bool];norm_num

theorem bec_out (h : ε ∈ Probability) {g : Bias → ℝ} (hg : Continuous g) :
    av (out fair (localTest (bec h))) g =
    ε * g fair + (1-ε)/2 * (g (atom true) + g (atom false)) := by
  rw [(local_block _).out_test _ hg,localTest,draw,Selection.Dist.uniform_E]
  let w := fun y => (fair : Bool → ℝ)*(fun x => (Fintype.card (Option Bool):ℝ)* bec h x y)
  have he : w none = (3*ε) • (fair : Bool → ℝ) := by
    funext x
    simp [w,bec_eval];ring
  have ha (u : Bool) : w (some u) = (3*((1-ε)/2)) • (atom u : Bool → ℝ) := by
    funext x
    cases u <;> cases x <;> norm_num [w,bec_eval,fair_eval,atom_apply] <;> ring
  change (∑ y, weighted fair g (w y)) / _ = _
  rw [Fintype.sum_option,Fintype.sum_bool,he,ha,ha,
    weighted_scale fair g (Selection.Dist.nn fair) (mul_nonneg (by norm_num) h.1),
    weighted_scale fair g (Selection.Dist.nn (atom true)) (by linarith [h.2]),
    weighted_scale fair g (Selection.Dist.nn (atom false)) (by linarith [h.2]),
    weighted_dist,weighted_dist,weighted_dist]
  norm_num
  ring

theorem coded_stack (h : ε ∈ Probability) (l : ∀ j, TrialRule e (D j) (z j)) :
    Falls e (remaining fair (localTest (bec h) ⋆ₛ stack D))
      (ε * amount (fun i => ∏ j, z j i)) := by
  have hh := stack_chan (by norm_num : (1:ℝ) ≤ 2) (fun j => (l j).regular)
  rw [remaining,(local_block _).tower hh fair entropy_ct,bec_out (g := fun p => av (out p (stack D)) entropy) h ((av_ct entropy_ct).comp hh.out_ct),
    hh.out_atom,hh.out_atom,av_pure,av_pure,
    show entropy (atom true) = 0 by simp [entropy,Selection.Dist.atom_E,atom_apply],
    show entropy (atom false) = 0 by simp [entropy,Selection.Dist.atom_E,atom_apply],
    add_zero,mul_zero,add_zero]
  have hu := trial_stack l fair Weight.one
  simp only [one_mul,mag_fair,bill_zero,← entropy_bit] at hu
  exact ⟨mul_le_mul_of_nonneg_left hu.1 h.1,fun v => congrArg (ε * ·) (hu.2 v)⟩


end
end OnePool.Erasure
