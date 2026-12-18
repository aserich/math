module
public import Sockets.Star

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} [Fintype S] [Fintype Q] {k d : ℕ} {a b C c t δ ε η : ℝ}
  {M : Model S Q k} {tag : Fin k → Y} {p : Dist S} {μ ν : Fin k → Trial Q} {i j : Fin k}

variable {ρ : Pattern k} {u : Fin (k+1) → Inputs Q k}
  {U : (Fin k → Trial Q) → Dist S → ℝ} {w : Ports k → Dist Q}

def groupInputs (w : Ports k → Dist Q) (r : Fin (k+1)) (j : Fin k) := w (r,j)

theorem stars_average (M : Model S Q k) (ρ : Pattern k) (w : Ports k → Dist Q)
    (x : S) (v : Fin (k+1) → Config Q k → ℝ) :
    (joint w).E (fun z => ∏ i, v i (useRow M ρ i (x,z))) =
      ∏ i, ((joint (groupInputs w i)).image (feed M ρ i x)).E (v i) := by
  let f (z : Fin (k+1) → Config Q k) := ∏ i, v i (feed M ρ i x (z i))
  have he := (joint w).image_E (fun z i j => z (i,j)) f
  rw [joint_rows] at he
  refine he.symm.trans ?_
  simp only [Dist.image_E]
  exact joint_E_prod (fun i => joint (groupInputs w i)) (fun i z => v i (feed M ρ i x z))

theorem collapse_star (M : Model S Q k) (ρ : Pattern k) (w : Ports k → Dist Q) :
    collapse (starObs M ρ) (joint w) =
      M.localObs ⋆ₛ stack (absorbed M ρ (groupInputs w)) := by
  ext f
  rw [collapse_apply,starObs,together,together,pull_apply]
  refine congrArg M.localObs (funext fun l => ?_)
  rw [stack_pull]
  unfold absorbed shrink
  rw [stack_map]
  refine congrArg (tensor (fun _ : Fin (k+1) => M.factor))
    (funext fun v => congrArg f (funext fun x => ?_))
  simp only [Pi.mul_apply,Function.comp_apply,Dist.left,stars_average]

variable [DecidableEq Y]

theorem Ready.absorb_split (l : Ready M tag b) (ρ : Pattern k)
    (u : Fin (k+1) → Inputs Q k) :
    M.localObs ⋆ₛ stack (absorbed M ρ u) =
      (M.localObs ⋆ₛ stack (Sockets.routedIn M ρ (Fin.tail u))) ⋆ₛ
        (shrink M.factor (fun _ : S => joint (u 0)) ⋆ₛ
          stack (fun j => Sockets.unobserved M (ρ j) (u j.succ))) := by
  let V := Sockets.routedIn M ρ (Fin.tail u)
  let W (j) := Sockets.unobserved M (ρ j) (u j.succ)
  have he : Fin.tail (absorbed M ρ u) = fun j => V j ⋆ₛ W j :=
    funext fun j => absorbed_succ M ρ u j
  rw [stack_next,absorbed_zero,he,Bundle.merge
    (V := V) (W := W) (l.routedIn _ _) (fun j => l.unobserved _ _),
    (shrink_block l.fac (fun _ : S => joint (u 0))).slide (stack_block l.ge
      (l.routedIn ρ (Fin.tail u))),together_assoc M.localObs]

theorem Ready.remainder (l : Ready M tag b) {L : Rate S} (h : Block L a)
    (x : Fin d → Option (Fin k)) (u : Fin d → Inputs Q k) (p : Dist S) :
    gain (L ⋆ₛ stack (fun j => Sockets.unobserved M (x j) (u j))) p =
      gain L p + ∑ j, restFee M (x j) (u j) ∧
    out p (L ⋆ₛ stack (fun j => Sockets.unobserved M (x j) (u j))) = out p L := by
  induction d generalizing a L with
  | zero => simp [together_skip]
  | succ d ih =>
    rw [stack_next,← together_assoc,Fin.sum_univ_succ]
    have ht := ih (h.times (l.unobserved (x 0) (u 0))) (Fin.tail x) (Fin.tail u)
    refine ⟨ht.1.trans ?_,ht.2.trans ?_⟩
    · rw [← add_assoc]
      refine congrArg (· + ∑ j : Fin d, restFee M (x j.succ) (u j.succ)) ?_
      cases x 0 with
      | none => exact add_shrink h.toChan l.fac.toChan _ _
      | some => simp [Sockets.unobserved,restFee,together_skip]
    cases x 0 with
    | none => exact append_scalar l.fac h.toChan _ _
    | some => simp [Sockets.unobserved,together_skip]

end
end Sockets

