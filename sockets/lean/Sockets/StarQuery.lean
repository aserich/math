module
public import Sockets.Absorb

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} [Fintype S] [Fintype Q] {k d : ℕ} {a b C c t δ ε η : ℝ}
  {M : Model S Q k} {tag : Fin k → Y} {p : Dist S} {μ ν : Fin k → Trial Q} {i j : Fin k}

variable {ρ : Pattern k} {u : Fin (k+1) → Inputs Q k}
  {U : (Fin k → Trial Q) → Dist S → ℝ} {w : Ports k → Dist Q}

def singleOut (M : Model S Q k) (D : Fin k → Rate S) :=
  out M.prior (M.localObs ⋆ₛ stack D)

def rootSingle (M : Model S Q k) (ρ : Pattern k) (u : Fin k → Inputs Q k) :=
  single M.prior M.localObs (routedIn M ρ u)

def rootObserve (M : Model S Q k) (ρ : Pattern k) (u : Fin k → Inputs Q k)
    (f : Dist S → ℝ) :=
  av (singleOut M (routedIn M ρ u)) f

variable [DecidableEq Y]

theorem Ready.star_formula (l : Ready M tag b) (ρ : Pattern k)
    (u : Fin (k+1) → Inputs Q k) :
    gain (M.localObs ⋆ₛ stack (absorbed M ρ u)) M.prior =
      rootSingle M ρ (Fin.tail u) + edge M.factor (u 0) +
        ∑ j, restFee M (ρ j) (u j.succ) ∧
    out M.prior (M.localObs ⋆ₛ stack (absorbed M ρ u)) =
      singleOut M (Sockets.routedIn M ρ (Fin.tail u)) := by
  let L := M.localObs ⋆ₛ stack (Sockets.routedIn M ρ (Fin.tail u))
  have hl : Block L (b*b^k) := l.loc.times (stack_block l.ge (l.routedIn _ _))
  have hh := l.remainder (hl.times (shrink_block l.fac (fun _ : S => joint (u 0))))
    ρ (Fin.tail u) M.prior
  rw [l.absorb_split,← together_assoc (M.localObs ⋆ₛ _)]
  rw [add_shrink hl.toChan l.fac.toChan,append_scalar l.fac hl.toChan] at hh
  exact hh

theorem Ready.star_pay (l : Ready M tag b) (ρ : Pattern k)
    (w : Ports k → Dist Q) (μ : Fin k → Trial Q) :
    rootPay M.prior (starObs M ρ) μ (joint w) =
      rootSingle M ρ (Fin.tail (groupInputs w)) + edge M.factor (groupInputs w 0) +
        ∑ j, restFee M (ρ j) (groupInputs w j.succ) := by
  rw [rootPay,gain_collapse,collapse_star]
  exact (l.star_formula ρ _).1

theorem Ready.star_look (l : Ready M tag b) (ρ : Pattern k)
    (w : Ports k → Dist Q) (μ : Fin k → Trial Q) (hu : Continuous (U μ)) :
    rootLook M.prior (starObs M ρ) U μ (joint w) =
      rootObserve M ρ (Fin.tail (groupInputs w)) (U μ) := by
  rw [rootLook,out_collapse (l.star ρ) _ _ hu,collapse_star,(l.star_formula ρ _).2]
  rfl

end
end Sockets

