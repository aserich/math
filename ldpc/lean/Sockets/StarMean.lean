module
public import Sockets.Assignment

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

def linearize (v : X → Inputs Q k) (w : Fin (k+1) → X) (x : Ports k) :=
  v (w x.1) x.2

omit [Fintype X] in
theorem linearize_tail (v : X → Inputs Q k) (x : X) (w : Fin k → X) :
    Fin.tail (groupInputs (linearize v (Fin.cons x w))) = v ∘ w := by
  ext i
  simp [Fin.tail,groupInputs,linearize]

omit [Fintype X] in
theorem linearize_first (v : X → Inputs Q k) (x : X) (w : Fin k → X) :
    groupInputs (linearize v (Fin.cons x w)) 0 = v x := by
  ext i
  simp [groupInputs,linearize]

theorem rest_zero (M : Model S Q k) (x : Option (Fin k)) (u : Inputs Q k) :
    restFee M x u = idleFee x * edge M.factor u := by
  cases x <;> simp [restFee,idleFee]

variable [DecidableEq Y]

theorem Ready.rest_cost (l : Ready M tag b) (hv : Represents μ L v)
    (ρ : Pattern k) :
    (iid L k).E (fun w => ∑ j : Fin k, restFee M (ρ j) (v (w j))) =
      ∑ j, idleFee (ρ j) * H M.factor μ := by
  rw [Dist.sum (iid L k) univ (fun w j => restFee M (ρ j) (v (w j)))]
  have he : L.E (fun x => edge M.factor (v x)) = H M.factor μ :=
    (hv.test _ (edge_ct l.fac.toRegular)).symm
  refine sum_congr rfl fun j _ => ?_
  simp only [rest_zero,Dist.left]
  exact congrArg (idleFee (ρ j) * ·)
    ((joint_one (fun _ : Fin k => L) j (fun x => edge M.factor (v x))).trans he)

theorem Ready.penalty_choice (l : Ready M tag b) (h : Choice P M.routing t)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hv : Represents μ L v)
    (j : Fin k) (hu : Continuous (U μ)) :
    (joint P).E (fun ρ => (iid L (k+1)).E (fun w =>
      idleFee (ρ j) * rootLook M.prior (starObs M ρ) U μ (joint (linearize v w)))) =
      (1-t) * av (hole M.prior M.localObs (receive M (stage Q k t) μ) j) (U μ) := by
  simp only [l.star_look _ _ _ hu,iid_succ,linearize_tail,Dist.const]
  exact l.hole_choice h ht hv j hu

theorem Ready.pattern_pay (l : Ready M tag b) (hv : Represents μ L v) (ρ : Pattern k) :
    (iid L (k+1)).E (fun w => rootPay M.prior (starObs M ρ) μ (joint (linearize v w))) =
      (iid L k).E (fun w => rootSingle M ρ (v ∘ w)) + H M.factor μ +
        ∑ j, idleFee (ρ j) * H M.factor μ := by
  have he : L.E (fun x => edge M.factor (v x)) = H M.factor μ :=
    (hv.test _ (edge_ct l.fac.toRegular)).symm
  have hh (x : X) (w : Fin k → X) (j : Fin k) :
      groupInputs (linearize v (Fin.cons x w)) j.succ = v (w j) :=
    congrFun (linearize_tail v x w) j
  simp only [l.star_pay,iid_succ,linearize_tail,linearize_first,hh,Dist.add,Dist.const,
    he,l.rest_cost hv]

theorem Ready.average_pay (l : Ready M tag b) (h : Choice P M.routing t)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hv : Represents μ L v) :
    (joint P).E (fun ρ => (iid L (k+1)).E (fun w =>
      rootPay M.prior (starObs M ρ) μ (joint (linearize v w)))) =
      insertion M t μ + k * H M.factor μ := by
  have he (j) : (joint P).E (fun ρ => idleFee (ρ j)) = 1-t :=
    (joint_one P j idleFee).trans (h.idle_average j)
  simp only [l.pattern_pay hv,Dist.add,Dist.const,l.single_choice h ht hv]
  rw [Dist.sum (joint P) univ (fun ρ j => idleFee (ρ j) * H M.factor μ)]
  simp only [Dist.right,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,insertion]
  ring

end
end Sockets

