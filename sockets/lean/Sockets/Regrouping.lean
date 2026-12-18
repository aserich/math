module
public import Sockets.Coordinates

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S T Q : Type} {k d m : ℕ} {a b c h A B : ℝ} {v : Fin k → Fin d}
  {i : Fin d} {j : Fin k} {D E : Fin k → Rate Q} {L K : Fin d → Rate Q}

theorem merge_same (ha : 1 ≤ a) (hb : 1 ≤ b) (h : ∀ i, Chan (D i) a) (r : ∀ i, Chan (E i) b) :
    Same (stack D ⋆ₛ stack E) (stack fun i => D i ⋆ₛ E i) := by
  induction k with
  | zero => simp only [stack_nil,together_skip];exact Same.refl _
  | succ k ih =>
    have ht (i : Fin k) : Chan (Fin.tail D i) a := h i.succ
    have hu (i : Fin k) : Chan (Fin.tail E i) b := r i.succ
    rw [stack_next,stack_next,stack_next,together_assoc,together_assoc]
    apply same_left
    rw [← together_assoc]
    refine eq_trans (same_right (stack_chan hb hu).toRegular ((stack_chan ha ht).flip (r 0))) ?_
    rw [together_assoc]
    exact same_left _ (ih ht hu)

theorem combine_rows (ha : 1 ≤ a) (hb : 1 ≤ b) (h : ∀ i, Chan (L i) a) (r : ∀ i, Chan (K i) b) :
    Same (testRow L ⋆ₛ testRow K) (testRow fun i => L i ⋆ₛ K i) := by
  simp only [testRow,pull_times]
  exact merge_same ha hb (fun i => (h i).lift_map _) (fun i => (r i).lift_map _)

def keepFor (v : Fin k → Fin d) (D : Fin k → Rate Q) (i : Fin d) (j : Fin k) :=
  if i = v j then D j else skipObs

def liftTo (v : Fin k → Fin d) (D : Fin k → Rate Q) (j : Fin k) :=
  pull (D j) (fun z : Config Q d => z (v j))

def sites (v : Fin k → Fin d) (L : Fin d → Rate Q) (D : Fin k → Rate Q) (i : Fin d) :=
  L i ⋆ₛ stack (keepFor v D i)

theorem keep_chan (v : Fin k → Fin d) (hb : 1 ≤ b) (h : ∀ j, Chan (D j) b)
    (i : Fin d) (j : Fin k) : Chan (keepFor v D i j) b := by
  unfold keepFor
  split
  · exact h _
  exact skip_chan hb

theorem site_chan (v : Fin k → Fin d) (h : ∀ i, Chan (L i) a)
    (hb : 1 ≤ b) (r : ∀ j, Chan (D j) b) (i : Fin d) :
    Chan (sites v L D i) (a*b^k) :=
  (h i).both (stack_chan hb (keep_chan v hb r i))

theorem testRow_singleton (i : Fin d) (R : Rate Q) :
    testRow (fun j => if j=i then R else skipObs) =
      pull R (fun z : Config Q d => z i) := by
  refine Eq.trans ?_ (stack_singleton i _)
  apply congrArg stack
  funext j
  by_cases e : j=i <;> simp [e]

theorem distribute (v : Fin k → Fin d) (hb : 1 ≤ b) (r : ∀ i, Chan (D i) b) :
    Same (stack (liftTo v D)) (testRow fun i => stack (keepFor v D i)) := by
  induction k with
  | zero =>
    simp only [stack_nil]
    rw [show (fun _ : Fin d => (skipObs : Rate Q)) = vacant Q d by rfl,testRow_blank]
    exact Same.refl _
  | succ k ih =>
    have ht (i : Fin k) : Chan (Fin.tail D i) b := r i.succ
    have hr (i : Fin d) : Chan (if i=v 0 then D 0 else skipObs) b := keep_chan v hb r i 0
    have hu (i : Fin d) := stack_chan hb (keep_chan (Fin.tail v) hb ht i)
    rw [stack_next]
    refine eq_trans (same_left _ (ih (Fin.tail v) ht)) ?_
    change Same (pull (D 0) (fun z : Config Q d => z (v 0)) ⋆ₛ _) _
    rw [← testRow_singleton]
    refine eq_trans (combine_rows hb (one_le_pow₀ hb) hr hu) ?_
    have he (i) := stack_next (keepFor v D i)
    rw [funext he]
    exact Same.refl _

theorem site_regroup (v : Fin k → Fin d) (ha : 1 ≤ a) (h : ∀ i, Chan (L i) a)
    (hb : 1 ≤ b) (r : ∀ j, Chan (D j) b) :
    Same (testRow L ⋆ₛ stack (liftTo v D)) (testRow (sites v L D)) :=
  eq_trans (same_left _ (distribute v hb r))
    (combine_rows ha (one_le_pow₀ hb) h (fun i => stack_chan hb (keep_chan v hb r i)))

end
end Sockets

