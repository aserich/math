module
public import Sockets.Tensor
public import Sockets.Compare

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {L K M N : Rate S} {a b d : ℝ} {u v : S → ℝ}

variable {k : ℕ} {D E : Fin k → Rate S}

theorem eq_trans {X : Type} [TopologicalSpace X] {A B C : Eval X}
    (h : Same A B) (r : Same B C) : Same A C :=
  ⟨fun f hf => (h.test f hf).trans (r.test f hf)⟩

theorem same_left (M : Rate S) (h : Same L K) : Same (M ⋆ₛ L) (M ⋆ₛ K) :=
  ⟨fun f hf => congrArg M (funext fun u =>
    h.test (fun v => f (u*v)) (hf.comp (continuous_const.mul continuous_id)))⟩

theorem same_right (r : Regular M) (h : Same L K) : Same (L ⋆ₛ M) (K ⋆ₛ M) :=
  ⟨fun f hf => h.test _ (r.vary (f := fun u v => f (u*v))
    (hf.comp (continuous_fst.mul continuous_snd)))⟩

def stack (D : Fin k → Rate S) : Rate S := push (tensor D) word

@[simp] theorem stack_nil (D : Fin 0 → Rate S) : stack D = skipObs := by
  ext f
  simp [stack,tensor,push,skipObs,point]

theorem stack_next (D : Fin (k+1) → Rate S) :
    stack D = D 0 ⋆ₛ stack (Fin.tail D) := by
  ext f
  simp only [stack,push,tensor,word_cons,together]

theorem stack_chan (_hb : 1 ≤ b) (h : ∀ i, Chan (D i) b) : Chan (stack D) (b^k) := by
  induction k with
  | zero => rw [stack_nil,pow_zero]; exact skip_chan le_rfl
  | succ k ih =>
    rw [stack_next,pow_succ']
    exact (h 0).both (ih (D := Fin.tail D) fun i => h i.succ)

theorem stack_var {Z : Type} [TopologicalSpace Z] {G : Z → Fin k → Rate S}
    (h : ∀ i, Varies fun z => G z i) : Varies fun z => stack (G z) := by
  have ht : Varies fun z => tensor (G z) := vary_tensor (G := G) h
  intro A _ a f ha hf
  exact Varies.push_map (G := fun z => tensor (G z)) (v := fun _ => word)
    @ht ((word_ct k).comp continuous_snd) ha hf

theorem stack_order (ha : 1 ≤ a) (hb : 1 ≤ b) (h : ∀ i, Chan (D i) a)
    (r : ∀ i, Chan (E i) b) (ho : ∀ i, Finer (D i) (E i)) : Finer (stack D) (stack E) := by
  induction k with
  | zero => rw [stack_nil,stack_nil]; exact Finer.refl _
  | succ k ih =>
    rw [stack_next,stack_next]
    have h' (i : Fin k) : Chan (Fin.tail D i) a := h i.succ
    have r' (i : Fin k) : Chan (Fin.tail E i) b := r i.succ
    exact compare_both (h 0) (r 0) (stack_chan ha h') (stack_chan hb r')
      (ho 0) (ih h' r' (fun i => ho i.succ))

def omitAt (D : Fin k → Rate S) (i : Fin k) := Function.update D i skipObs

theorem omit_chan (hb : 1 ≤ b) (h : ∀ i, Chan (D i) b) (j i : Fin k) :
    Chan (omitAt D j i) b := by
  by_cases e : i = j
  · rw [e,omitAt,Function.update_self]
    exact skip_chan hb
  rw [omitAt,Function.update_of_ne e]
  exact h i

theorem omit_order (ho : ∀ i, Finer (D i) (E i)) (j i : Fin k) :
    Finer (omitAt D j i) (omitAt E j i) := by
  by_cases e : i = j
  · rw [e,omitAt,omitAt,Function.update_self,Function.update_self]
    exact Finer.refl _
  rw [omitAt,omitAt,Function.update_of_ne e,Function.update_of_ne e]
  exact ho i

theorem stack_at (hb : 1 ≤ b) (h : ∀ i, Chan (D i) b) (r : Chan L a) (i : Fin k) :
    Same (stack (Function.update D i L)) (stack (omitAt D i) ⋆ₛ L) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [omitAt,stack_next,Function.update_self,Fin.tail_update_zero,skip_together]
      exact r.flip (stack_chan (D := Fin.tail D) hb fun j => h j.succ)
    simp only [omitAt,stack_next,Function.update_of_ne (Fin.succ_ne_zero j).symm,
      Fin.tail_update_succ,together_assoc]
    exact same_left _ (ih (D := Fin.tail D) (fun l => h l.succ) j)

theorem stack_split (hb : 1 ≤ b) (h : ∀ i, Chan (D i) b) (i : Fin k) :
    Same (stack D) (stack (omitAt D i) ⋆ₛ D i) := by
  simpa only [Function.update_eq_self] using stack_at hb h (h i) i
end
end Sockets

