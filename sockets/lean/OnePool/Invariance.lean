module
public import OnePool.Charge

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]
  {P : Profile Bool Unit d m k}
  {q : Fin m → Selection.Dist T} {z : Fin m → T → ℝ}
  {X Z : Type} {L K : Rate X} {g : X → X}

/-- Permuting the input coordinates does not change the distribution
    of likelihood vectors under the reference. -/
def Invariant (g : X → X) (L : Rate X) :=
  ∀ f, L (fun v => f (v ∘ g)) = L f

theorem id_invariant (L : Rate X) : Invariant id L := fun _ => rfl

theorem blank_invariant (g : X → X) : Invariant g skipObs := fun _ => rfl

theorem Invariant.both (hl : Invariant g L) (hk : Invariant g K) :
    Invariant g (L ⋆ₛ K) := by
  intro f
  refine Eq.trans ?_ (hl fun u => K fun v => f (u*v))
  exact congrArg L (funext fun u => hk fun v => f ((u ∘ g) * v))

theorem stack_invariant {D : Fin k → Rate X} (hd : ∀ i, Invariant g (D i)) :
    Invariant g (stack D) := by
  induction k with
  | zero => rw [stack_nil]; exact blank_invariant g
  | succ k ih =>
    rw [stack_next]
    exact (hd 0).both (ih (D := Fin.tail D) fun i => hd i.succ)

theorem Invariant.pullback (hl : Invariant g L) (v : Z → X) (h : Z → Z)
    (hv : ∀ x, v (h x) = g (v x)) : Invariant h (pull L v) := by
  intro f
  refine Eq.trans ?_ (hl fun u => f (u ∘ v))
  exact congrArg L (funext fun u => congrArg f (funext fun x => congrArg u (hv x)))

theorem testRow_invariant {D : Fin k → Rate X} (h : Fin k → X → X)
    (hd : ∀ i, Invariant (h i) (D i)) :
    Invariant (fun z i => h i (z i)) (testRow D) :=
  stack_invariant fun i => (hd i).pullback _ _ fun _ => rfl

def complement (x : Bool) := !x

theorem bit_complement (x : Bool) : bit (complement x) = -bit x := by
  cases x <;> simp [complement,bit]

theorem soft_invariant (t : ℝ) : Invariant complement (soft t) := by
  intro f
  have he (y : Bool) :
      (fun c => 1 + bit y * (bit c * t)) ∘ complement =
        fun c => 1 + bit (complement y) * (bit c * t) := by
    funext c
    simp [bit_complement]
  unfold soft
  simp only [fair_E,he]
  exact congrArg (· / 2) (add_comm _ _)

theorem hard_invariant {j : Fin k} (hj : j ∈ I) (μ : Fin k → Belief) :
    Invariant complement (message (hard I) μ j) := by
  rw [message_soft hj]
  intro f
  exact congrArg (inputs μ) (funext fun p => soft_invariant _ f)


end
end OnePool
