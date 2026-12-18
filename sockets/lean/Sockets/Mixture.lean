module
public import Sockets.Schedule

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S T X U I : Type} {k d : ℕ} {a b : ℝ} {D : Fin k → Rate T} {L : Rate T}

variable [Fintype I] {U : Fin k → I → Rate S} {K : Rate S}

theorem mix_left (p : Dist I) (V : I → Rate S) (L : Rate S) :
    pick p V ⋆ₛ L = pick p fun i => V i ⋆ₛ L := rfl

theorem mix_right (p : Dist I) (V : I → Rate S) (r : Atomic K) :
    K ⋆ₛ pick p V = pick p fun i => K ⋆ₛ V i :=
  funext fun f => r.commute p (fun u i => V i fun v => f (u*v))

theorem stack_pick (p : Fin k → Dist I) (h : ∀ i j, Atomic (U i j)) :
    stack (fun i => pick (p i) (U i)) =
      pick (joint p) (fun w => stack (fun i => U i (w i))) := by
  induction k with
  | zero =>
    ext f
    simp [pick]
  | succ k ih =>
    rw [stack_next,mix_left]
    have he (v : I) :
        U 0 v ⋆ₛ stack (Fin.tail fun i => pick (p i) (U i)) =
        pick (joint (Fin.tail p))
          (fun w => U 0 v ⋆ₛ stack (fun i => U i.succ (w i))) := by
      change U 0 v ⋆ₛ stack (fun i => pick (Fin.tail p i) (Fin.tail U i)) = _
      rw [ih (Fin.tail p) (U := Fin.tail U) (fun i => h i.succ),mix_right _ _ (h 0 v)]
      rfl
    ext f
    simp only [he,pick,← tensor_E,tensor,Fin.cons_zero,stack_next]
    rfl

theorem sample_stack (p : Fin k → Dist I) (h : ∀ i j, Atomic (U i j)) (r : Atomic K)
    (f : (S → ℝ) → ℝ) :
    (K ⋆ₛ stack (fun i => pick (p i) (U i))) f =
      (joint p).E fun w => (K ⋆ₛ stack (fun i => U i (w i))) f := by
  rw [stack_pick p h,mix_right _ _ r]
  rfl

theorem mix_gain [Fintype S] (p : Fin k → Dist I) (h : ∀ i j, Atomic (U i j))
    (r : Atomic K) (q : Dist S) :
    single q K (fun i => pick (p i) (U i)) =
      (joint p).E fun w => single q K (fun i => U i (w i)) :=
  sample_stack p h r (fun v => ridge v q)

theorem mix_out [Fintype S] (p : Fin k → Dist I) (hb : 1 ≤ b) (h : ∀ i j, Block (U i j) b)
    (r : Block K a) (q : Dist S) {f : Dist S → ℝ} (hf : Continuous f) :
    av (out q (K ⋆ₛ stack (fun i => pick (p i) (U i)))) f =
      (joint p).E fun w => av (out q (K ⋆ₛ stack (fun i => U i (w i)))) f := by
  rw [(r.times (stack_block hb (fun i => pick_block (p i) hb (h i)))).out_test q hf,
    sample_stack p (fun i j => (h i j).atom) r.atom]
  exact (joint p).eq fun w =>
    ((r.times (stack_block hb fun i => h i (w i))).out_test q hf).symm

end
end Sockets

