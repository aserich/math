module
public import Sockets.Separate

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S T X U I : Type} {k d : ℕ} {a b : ℝ} {D : Fin k → Rate T} {L : Rate T}

theorem tensor_E [Fintype X] (p : Fin k → Dist X) (f : (Fin k → X) → ℝ) :
    tensor (fun i => (p i).E) f = (joint p).E f := by
  induction k with
  | zero =>
    rw [tensor]
    have he (v : Fin 0 → X) : f v = f Fin.elim0 := congrArg f (Subsingleton.elim _ _)
    exact (congrArg (joint p).E (funext he)).trans ((joint p).const _) |>.symm
  | succ k ih =>
    rw [tensor]
    change (p 0).E (fun x => tensor (fun i : Fin k => (Fin.tail p i).E)
      (fun z => f (Fin.cons x z))) = ∑ z : Fin (k+1) → X, (∏ i, p i (z i)) * f z
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => X)).sum_comp,Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ih]
    unfold Dist.E
    simp only [Finset.mul_sum,mul_assoc]
    rfl

theorem tensor_match [TopologicalSpace X] {E F : Fin k → Eval X}
    (h : ∀ i, Mean (E i)) (he : ∀ i, Same (E i) (F i)) : Same (tensor E) (tensor F) := by
  constructor
  intro f hf
  induction k with
  | zero => rfl
  | succ k ih =>
    have hm := tensor_mean (D := Fin.tail E) (fun i => h i.succ)
    have hc : Continuous fun x => tensor (Fin.tail E) fun z => f (Fin.cons x z) :=
      hm.vary (f := fun x z => f (Fin.cons x z)) (hf.comp (consWord_ct k))
    rw [tensor,tensor,(he 0).test _ hc]
    refine congrArg (F 0) (funext fun x => ih (E := Fin.tail E) (F := Fin.tail F)
      (fun i => h i.succ) (fun i => he i.succ) (fun z => f (Fin.cons x z)) ?_)
    exact hf.comp ((consWord_ct k).comp (continuous_const.prodMk continuous_id))

theorem tensor_discrete [Fintype T] [TopologicalSpace X] {E : Fin k → Eval X}
    (h : ∀ i, Mean (E i)) (u : Fin k → Dist T) (v : Fin k → T → X)
    (he : ∀ i, Same (E i) (push (u i).E (v i))) {f : (Fin k → X) → ℝ}
    (hf : Continuous f) :
    tensor E f = (joint u).E (fun w => f (fun i => v i (w i))) := by
  rw [(tensor_match h he).test _ hf,tensor_map (fun i => (u i).E) v,tensor_E]

theorem joint_row [Fintype T] (p : Wire d k → Dist T) (r : Fin d)
    (f : (Fin k → T) → ℝ) :
    (joint p).E (fun w => f (fun i => w (r,i))) =
      (joint fun i => p (r,i)).E f := by
  have he := (joint p).image_E (fun z i j => z (i,j)) (fun v => f (v r))
  rw [joint_rows,joint_one _ r f] at he
  exact he.symm

def coupledRows (D : Fin d → Rate (Config T k)) : Rate (Wire d k → T) :=
  stack fun i => pull (D i) (fun z j => z (i,j))

theorem coupled_block {D : Fin d → Rate (Config T k)} (hb : 1 ≤ b) (h : ∀ i, Block (D i) b) :
    Block (coupledRows D) (b^d) :=
  stack_block hb fun i => (h i).map _

theorem coupled_gain [Fintype T] {D : Fin d → Rate (Config T k)} (hb : 1 ≤ b)
    (h : ∀ i, Chan (D i) b) (p : Wire d k → Dist T) :
    gain (coupledRows D) (joint p) = ∑ i, edge (D i) (fun j => p (i,j)) :=
  gain_separate hb h (fun i => joint fun j => p (i,j)) (joint p) (fun i z j => z (i,j)) (joint_rows p)

end
end Sockets

