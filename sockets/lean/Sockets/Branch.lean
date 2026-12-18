module
public import Sockets.StarQuery

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} [Fintype S] [Fintype Q] {k d : ℕ} {a b C c t δ ε η : ℝ}
  {M : Model S Q k} {tag : Fin k → Y} {p : Dist S} {μ ν : Fin k → Trial Q} {i j : Fin k}

variable {ρ : Pattern k} {u : Fin (k+1) → Inputs Q k}
  {U : (Fin k → Trial Q) → Dist S → ℝ} {w : Ports k → Dist Q}

variable {X : Type} [Fintype X] {P : Fin k → Dist (Option (Fin k))} {R : Routing k}
  {L : Dist X} {v : X → Inputs Q k}

structure Choice (P : Fin k → Dist (Option (Fin k))) (R : Routing k) (t : ℝ) : Prop where
  eval : ∀ i (f : Option (Fin k) → ℝ),
    (P i).E f = (1-t) * f none + t * (R i).E (fun j => f (some j))

theorem joint_pair {Y : Type} [Fintype Y] (p : Fin k → Dist X) (q : Dist Y) :
    (joint fun i => (p i).prod q).image (fun z => (Prod.fst ∘ z,Prod.snd ∘ z)) =
      (joint p).prod (iid q k) := by
  refine image_via (joint fun i => (p i).prod q)
    (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => X) (fun _ => Y)) _ ?_
  intro z
  simp only [joint_apply,Dist.prod_apply,prod_mul_distrib]
  rfl

theorem pair_average {Y : Type} [Fintype Y] (p : Fin k → Dist X) (q : Dist Y)
    (f : (Fin k → X) → (Fin k → Y) → ℝ) :
    (joint p).E (fun x => (iid q k).E (f x)) =
      (joint fun i => (p i).prod q).E (fun z => f (Prod.fst ∘ z) (Prod.snd ∘ z)) := by
  refine (Dist.prod_E (joint p) (iid q k) (Function.uncurry f)).symm.trans ?_
  rw [← joint_pair,Dist.image_E]
  rfl

def idleFee (x : Option (Fin k)) : ℝ := x.elim 1 (fun _ => 0)

def offering (M : Model S Q k) (v : X → Inputs Q k) (j : Fin k)
    (x : Option (Fin k) × X) :=
  incomingAt M j x.1 (v x.2)

def assigned (M : Model S Q k) (P : Fin k → Dist (Option (Fin k))) (L : Dist X)
    (v : X → Inputs Q k) (j : Fin k) :=
  pick ((P j).prod L) (offering M v j)

theorem Choice.idle_average (h : Choice P R t) (j : Fin k) :
    (P j).E idleFee = 1-t := by
  rw [h.eval]
  simp [idleFee,Dist.const]

theorem Choice.omit (h : Choice P R t) (M : Model S Q k) (j : Fin k)
    (u : Fin k → Inputs Q k) (f : (Fin k → Rate S) → ℝ) :
    (joint P).E (fun ρ => idleFee (ρ j) * f (routedIn M ρ u)) =
      (1-t) * (joint P).E fun ρ => f (omitAt (routedIn M ρ u) j) := by
  have he (ρ) : routedIn M (Function.update ρ j none) u = omitAt (routedIn M ρ u) j := by
    funext i
    by_cases hz : i=j
    · rw [hz,omitAt,Function.update_self,routedIn,Function.update_self]
      rfl
    rw [omitAt,Function.update_of_ne hz,routedIn,routedIn,Function.update_of_ne hz]
  rw [← refresh_joint P j,← (joint P).left]
  refine (joint P).eq fun ρ => ?_
  rw [h.eval]
  simp only [he,Function.update_self,idleFee,Option.elim_none,Option.elim_some,
    one_mul,zero_mul,Dist.const,mul_zero,add_zero]

omit [Fintype X] in
theorem omit_offering (M : Model S Q k) (v : X → Inputs Q k)
    (z : Fin k → Option (Fin k) × X) (j : Fin k) :
    omitAt (routedIn M (Prod.fst ∘ z) (v ∘ Prod.snd ∘ z)) j =
      fun i => (if i=j then skipObs else offering M v i (z i)) := by
  funext i
  by_cases h : i=j
  · simp [omitAt,h]
  rw [omitAt,Function.update_of_ne h,ite_eq_right h]
  rfl

theorem assigned_omit (M : Model S Q k) (P : Fin k → Dist (Option (Fin k)))
    (L : Dist X) (v : X → Inputs Q k) (j : Fin k) :
    omitAt (assigned M P L v) j =
      fun i => pick ((P i).prod L) (fun x => if i=j then skipObs else offering M v i x) := by
  funext i f
  by_cases h : i=j
  · simp [h,omitAt,pick]
  simp [h,omitAt,pick,assigned]

end
end Sockets

