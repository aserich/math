module
public import Sockets.Stability

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} [Fintype S] [Fintype Q] {k d : ℕ} {a b C c t δ ε η : ℝ}
  {M : Model S Q k} {tag : Fin k → Y} {p : Dist S} {μ ν : Fin k → Trial Q} {i j : Fin k}

abbrev Pattern (k : ℕ) := Fin k → Option (Fin k)
abbrev Ports (k : ℕ) := Wire (k+1) k
abbrev Inputs (Q : Type) [Fintype Q] (k : ℕ) := Fin k → Dist Q

/-- Slot j on the fresh root receives one factor in position i, or is vacant. -/
def patchRow (M : Model S Q k) (j : Fin k) (x : Option (Fin k))
    (z : S) (v : Config Q k) : Config Q k :=
  x.elim v (fun i => Function.update v i (M.port j z))

def feed (M : Model S Q k) (ρ : Pattern k) :
    Fin (k+1) → S → Config Q k → Config Q k :=
  Fin.cons (fun _ x => x) fun j => patchRow M j (ρ j)

def useRow (M : Model S Q k) (ρ : Pattern k) (r : Fin (k+1)) (z : S × (Ports k → Q)) :=
  feed M ρ r z.1 (fun j => z.2 (r,j))

def starObs (M : Model S Q k) (ρ : Pattern k) : Rate (S × (Ports k → Q)) :=
  pull M.localObs Prod.fst ⋆ₛ stack fun r => pull M.factor (useRow M ρ r)

def starCap (k : ℕ) (b : ℝ) := b * b^(k+1)

omit [Fintype Q] in
theorem Ready.star [DecidableEq Y] (l : Ready M tag b) (ρ : Pattern k) :
    Block (starObs M ρ) (starCap k b) :=
  (l.loc.map Prod.fst).times (stack_block l.ge fun r => l.fac.map (useRow M ρ r))

def incomingAt (M : Model S Q k) (j : Fin k) (x : Option (Fin k)) (u : Inputs Q k) :
    Rate S :=
  x.elim skipObs fun i => pull (testAt M.factor u i) (M.port j)

def unobserved (M : Model S Q k) (x : Option (Fin k)) (u : Inputs Q k) : Rate S :=
  x.elim (shrink M.factor fun _ => joint u) fun _ => skipObs

def restFee (M : Model S Q k) (x : Option (Fin k)) (u : Inputs Q k) : ℝ :=
  x.elim (edge M.factor u) fun _ => 0

def routedIn (M : Model S Q k) (ρ : Pattern k) (u : Fin k → Inputs Q k) (j : Fin k) :=
  incomingAt M j (ρ j) (u j)

def absorbed (M : Model S Q k) (ρ : Pattern k) (u : Fin (k+1) → Inputs Q k)
    (r : Fin (k+1)) : Rate S :=
  shrink M.factor (fun z => (joint (u r)).image (feed M ρ r z))

variable [DecidableEq Y]

theorem Ready.incomingAt (l : Ready M tag b) (j : Fin k) (x : Option (Fin k))
    (u : Inputs Q k) : Block (incomingAt M j x u) b := by
  cases x with
  | none => exact blank l.ge
  | some i => exact (l.fac.slice u i).map _

theorem Ready.unobserved (l : Ready M tag b) (x : Option (Fin k))
    (u : Inputs Q k) : Block (unobserved M x u) b := by
  cases x with
  | none => exact shrink_block l.fac _
  | some => exact blank l.ge

theorem Ready.routedIn (l : Ready M tag b) (ρ : Pattern k) (u : Fin k → Inputs Q k) (j : Fin k) :
    Block (routedIn M ρ u j) b := l.incomingAt j _ _

omit [DecidableEq Y] in
theorem absorbed_zero (M : Model S Q k) (ρ : Pattern k) (u : Fin (k+1) → Inputs Q k) :
    absorbed M ρ u 0 = shrink M.factor (fun _ : S => joint (u 0)) := by
  simp only [absorbed,feed,Fin.cons_zero]
  rw [show (fun x : Config Q k => x) = id from rfl,Dist.image_id]

omit [DecidableEq Y] in
theorem absorbed_succ (M : Model S Q k) (ρ : Pattern k) (u : Fin (k+1) → Inputs Q k)
    (j : Fin k) :
    absorbed M ρ u j.succ =
      incomingAt M j (ρ j) (u j.succ) ⋆ₛ unobserved M (ρ j) (u j.succ) := by
  simp only [absorbed,feed,Fin.cons_succ,incomingAt,unobserved]
  unfold patchRow
  cases ρ j with
  | none =>
    simp only [Option.elim_none,skip_together]
    rw [show (fun x : Config Q k => x) = id from rfl,Dist.image_id]
  | some i =>
    simp only [Option.elim_some,together_skip,joint_set]
    rfl

end
end Sockets

