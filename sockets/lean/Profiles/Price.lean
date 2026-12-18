module
public import Profiles.AtSite

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]

namespace Packet
variable [DecidableEq T] (B : Packet T Q b)
variable {s : ℝ} (hb : 1 ≤ b) (ht : B.active) (h : 0 < s) (x : T → Trial Q)

omit [DecidableEq T] in
theorem charges :
    (∑ j, H (B.P.fac (B.P.check j)) (x ∘ B.t)) - ∑ r, H (B.P.fac r) (x ∘ B.t) =
      ∑ i, (B.r i).deduction x := by
  rw [← B.wiring.rows.number.sum_comp,Fintype.sum_sigma,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  change (∑ j, H (B.P.fac (B.P.check (B.ask i j))) (x ∘ B.t)) - _ = _
  simp only [B.check_at,B.H_same,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Check.deduction,sub_mul,one_mul]

theorem score_eq :
    B.P.worth 1 (x ∘ B.t) / s = (B.pop hb ht h).score x := by
  simp only [Population.score,pop,left,right,Stock.of_eval,Profile.worth,
    B.charges x,B.site_at hb ht h x,one_mul,sub_div]

variable [Nonempty Q]
theorem prior_eq (i : Fin B.k) :
    B.P.priorAt i = (B.pop hb ht h).prior (B.t i) := by
  let z := fun _ : T => pureLaw (Selection.Dist.uniform Q)
  apply Selection.Dist.ext
  intro u
  rw [← (B.pop hb ht h).bary z _ u,Population.update_formula _ _ _
    (Selection.Dist.continuous_apply u)]
  simp_rw [fun a j => (B.pop hb ht h).open_bary z a j u]
  exact lane_formula B.wiring.vars h i (fun j => B.P.prior (B.P.home j) u)
    (fun a _ => a.prior u) fun j l => by
      change B.P.prior (B.P.home (B.port j l)) u = _
      rw [B.at_home];rfl

theorem known_same (i) :
    (joint B.P.priorAt).E (trueCost (B.P.fac i)) =
      known (joint ((B.pop hb ht h).prior ∘ (B.r i).tag)) (B.r i).obs.rate := by
  have he (L : Rate (Config Q (B.r i).degree)) (p : Selection.Dist (Config Q B.k)) :
      known p (pull L (fun z => z ∘ B.ask i)) =
        known (p.image (fun z => z ∘ B.ask i)) L := by
    rw [known,known,Selection.Dist.image_E];rfl
  rw [← Inference.known_eq ((B.good hb).fac i).toChan]
  change known _ (pull (B.r i).obs.rate (fun z => z ∘ B.ask i)) = _
  rw [he,restrict_joint (B.ask_inj i)]
  have hp : B.P.priorAt = (B.pop hb ht h).prior ∘ B.t := funext (B.prior_eq hb ht h)
  rw [hp,Function.comp_assoc,B.ask_tag]

theorem conditional_eq :
    ((∑ i, (B.P.prior i).E (trueCost (B.P.obs i))) +
      ∑ i, (joint B.P.priorAt).E (trueCost (B.P.fac i))) / s =
        (B.pop hb ht h).conditional := by
  have he (i) : (B.P.prior i).E (trueCost (B.P.obs i)) = known (B.a i).prior (B.a i).obs.rate :=
    (Inference.known_eq (B.a i).ok.toChan _).symm
  simp_rw [he,B.known_same hb ht h]
  simp only [Population.conditional,pop,left,right,Stock.of_eval,add_div]


theorem price : meanCost B.P.model / s = (B.pop hb ht h).conditional := by
  let l := B.good hb
  have hx (x : Config Q B.d) :
      trueCost B.P.model.localObs x = ∑ i, trueCost (B.P.obs i) (x i) :=
    trueCost_stack l.ge (fun i => (l.obs i).map (fun z : Config Q B.d => z i)) x
  have hy (x) : trueCost B.P.model.factor x = ∑ r, trueCost (B.P.fac r) x :=
    trueCost_stack l.ge l.fac x
  have hz (i) : B.P.model.prior.E (fun z => trueCost (B.P.obs i) (z i)) =
      (B.P.prior i).E (trueCost (B.P.obs i)) := joint_one _ i _
  simp only [meanCost,B.P.prior_eq,funext hx,funext hy,Selection.Dist.sum,hz]
  exact B.conditional_eq hb ht h

end Packet

end
end Profiles

