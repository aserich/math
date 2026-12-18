module
public import Sockets.Panel

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S T X U I : Type} {k d : ℕ} {a b : ℝ} {D : Fin k → Rate T} {L : Rate T}

theorem tensor_map (E : Fin k → Eval X) (v : Fin k → X → U) (f : (Fin k → U) → ℝ) :
    tensor (fun i => push (E i) (v i)) f = tensor E (fun w => f (fun i => v i (w i))) := by
  induction k with
  | zero =>
    simp only [tensor]
    exact congrArg f (funext fun i => i.elim0)
  | succ k ih =>
    simp only [tensor,push]
    refine congrArg (E 0) (funext fun x => ?_)
    refine (ih (Fin.tail E) (Fin.tail v) (fun w => f (Fin.cons (v 0 x) w))).trans ?_
    refine congrArg (tensor (Fin.tail E)) (funext fun w => congrArg f (funext fun i => ?_))
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    simp [Fin.tail]

theorem stack_map (E : Fin k → Eval X) (v : Fin k → X → S → ℝ) (f : (S → ℝ) → ℝ) :
    stack (fun i => push (E i) (v i)) f =
      tensor E (fun w => f (fun x => ∏ i, v i (w i) x)) :=
  tensor_map E v (fun z => f (word z))

theorem stack_pull (D : Fin k → Rate T) (v : Fin k → S → T) (f : (S → ℝ) → ℝ) :
    stack (fun i => pull (D i) (v i)) f =
      tensor D (fun w => f (fun x => ∏ i, w i (v i x))) :=
  stack_map D (fun i u => u ∘ v i) f

variable [Fintype T]

theorem joint_E_prod [Fintype I] [DecidableEq I] (p : I → Dist T) (v : I → T → ℝ) :
    (joint p).E (fun z => ∏ i, v i (z i)) = ∏ i, (p i).E (v i) := by
  simp only [Dist.E,joint_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i z => p i z * v i z)).symm

/-- Average the likelihood at a new root over the independent hidden inputs. -/
def shrink (L : Rate T) (v : S → Dist T) : Rate S :=
  push L (fun w x => (v x).E w)

theorem shrink_chan (h : Chan L b) (v : S → Dist T) : Chan (shrink L v) b :=
  ⟨⟨h.push_map (v := fun w x => (v x).E w) (continuous_pi fun _ =>
    Dist.continuous_E continuous_const continuous_apply),h.ge,
    Supports.push_map h.supp (v := fun w x => (v x).E w) (continuous_pi fun _ =>
      Dist.continuous_E continuous_const continuous_apply)
      fun _ hw x => (v x).bounds hw⟩,h.unit,fun x => h.mean_lik (v x)⟩

theorem shrink_block (h : Block L b) (v : S → Dist T) : Block (shrink L v) b :=
  ⟨shrink_chan h.toChan v,h.atom.comp _,fun r => h.ord fun _ hw =>
    r _ fun x => (v x).bounds hw⟩

variable [Fintype S]

theorem gain_shrink (L : Rate T) (p : Dist T) (q : Dist S) :
    gain (shrink L (fun _ => p)) q = gain L p := by
  simp only [gain,ridge,shrink,push,Dist.const]

theorem add_shrink {K : Rate S} (h : Chan K a) (l : Chan L b) (p : Dist T) (q : Dist S) :
    gain (K ⋆ₛ shrink L (fun _ => p)) q = gain K q + gain L p := by
  rw [h.chain (shrink_chan l _)]
  rw [show gain (shrink L (fun _ : S => p)) = fun _ => gain L p from
    funext fun _ => gain_shrink _ _ _,av_const]

theorem gain_scalars (hb : 1 ≤ b) (h : ∀ i, Chan (D i) b) (p : Fin k → Dist T) (q : Dist S) :
    gain (stack fun i => shrink (D i) (fun _ => p i)) q = ∑ i, gain (D i) (p i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht (i : Fin k) : Chan (shrink (D i.succ) (fun _ : S => p i.succ)) b :=
      shrink_chan (h i.succ) _
    have hh := stack_chan hb ht
    rw [stack_next,Fin.sum_univ_succ]
    refine (same_gain ((shrink_chan (h 0) (fun _ : S => p 0)).flip hh) q).trans ?_
    rw [add_shrink hh (h 0),add_comm]
    exact congrArg (_ + ·) (ih (D := Fin.tail D) (fun i => h i.succ) (Fin.tail p))

theorem gain_separate (hb : 1 ≤ b) (h : ∀ i, Chan (D i) b) (p : Fin k → Dist T) (q : Dist S)
    (v : Fin k → S → T) (he : q.image (fun z i => v i z) = joint p) :
    gain (stack fun i => pull (D i) (v i)) q = ∑ i, gain (D i) (p i) := by
  rw [← gain_scalars hb h p q,gain,gain,stack_pull]
  unfold shrink
  rw [stack_map]
  apply congrArg (tensor D)
  funext w
  unfold ridge
  rw [Dist.const,← joint_E_prod,← he,Dist.image_E]

theorem gain_testRow (hb : 1 ≤ b) (h : ∀ i, Chan (D i) b) (p : Fin k → Dist T) :
    gain (testRow D) (joint p) = ∑ i, gain (D i) (p i) :=
  gain_separate hb h p (joint p) (fun i v => v i) (Dist.image_id _)

end
end Sockets

