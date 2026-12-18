module
public import Profiles.Statement
public import Sockets.Variation
public import Selection.TotalCorrelation

@[expose] public section
open Real Finset Filter Topology MeasureTheory
noncomputable section
namespace Profiles
open Sockets Selection


variable {X Q T : Type} [Fintype Q] [Nonempty Q] {b : ℝ}

theorem finite_entropy (p : Selection.Dist Q) : entropy p ∈ Set.Icc (0:ℝ) (log (Fintype.card Q)) := by
  constructor
  · exact neg_nonneg.mpr (sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (p.nn i) (Real.log_nonpos (p.nn i) (p.le i)))
  have hp (i : Q) : Selection.Dist.uniform Q i = (Fintype.card Q : ℝ)⁻¹ := rfl
  have he := entropy_le (p:=p) (q:=Selection.Dist.uniform Q) fun i _ => by rw [hp];positivity
  simpa only [hp,p.const,Real.log_inv,neg_neg] using he

omit [Nonempty Q] in
theorem independent_entropy [Fintype X] [DecidableEq X] (q : X → Selection.Dist Q) :
    entropy (joint q) = ∑ i, entropy (q i) := by
  let e := Fintype.equivFin X
  rw [← e.symm.sum_comp (fun i => entropy (q i))]
  refine Eq.trans ?_ (entropy_joint (q ∘ e.symm))
  rw [entropy,entropy,← joint_change q e,Selection.Dist.image_E,joint_change]
  congr 1
  apply Selection.Dist.eq
  intro i
  simp only [joint_apply,Function.comp_apply]
  rw [e.symm.prod_comp (fun a => q a (i a))]

variable (G : Experiment T Q b)
def Experiment.priorEntropy := ∑ i, entropy (G.a i).prior
def Experiment.residual := G.priorEntropy - G.cost .information

theorem Experiment.bounds :
    0 ≤ G.cost .information ∧ G.cost .information ≤ G.priorEntropy ∧
    G.priorEntropy ≤ Fintype.card G.X * log (Fintype.card Q) := by
  let p := joint (fun x => (G.a x).prior)
  let C (e : Deck G.tag) : Report (G.X → Q) :=
    (∏ x, useOwner (G.a x) x) * ∏ j, useCheck (G.r j) (G.plan.places e j)
  have he : G.cost .information = (shuffle G.tag).E (fun e => Inference.info p (C e).rate) := rfl
  rw [he]
  refine ⟨le_trans ((shuffle G.tag).const 0).symm.le
    ((shuffle G.tag).mono fun e => Inference.info_nn (C e).block.toChan p),?_,?_⟩
  · refine le_trans ((shuffle G.tag).mono (g := fun _ => G.priorEntropy) ?_)
      ((shuffle G.tag).const _).le
    intro e
    rw [Inference.info_entropy (C e).block.toChan]
    have hn : 0 ≤ remaining p (C e).rate := (av_mean _).pos entropy_ct fun q _ =>
      (finite_entropy q).1
    exact (sub_le_self _ hn).trans_eq (independent_entropy _)
  have hb := sum_le_sum (s:=univ) (fun i _ => (finite_entropy (G.a i).prior).2)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using! hb

variable [DecidableEq T] (P : Population T Q b)

def Population.priorEntropy := P.left.eval (fun a => entropy a.prior)

theorem Population.prior_limit {Z : Type} {L : Filter Z} {size : Z → ℝ}
    {H : Z → Experiment T Q b} {h : ∀ i, 0 < size i} (g : Approaches H h L P) :
    Tendsto (fun i => (H i).priorEntropy / size i) L (𝓝 P.priorEntropy) := by
  have hc : Continuous fun l : LeftStock T Q b => l.eval (fun a => entropy a.prior) := by
    refine Stock.eval_ct (d₀:=Owner.toSlots (T:=T) (Q:=Q) (b:=b)) (f:=fun (_ : LeftStock T Q b) (a : Owner T Q b) => entropy a.prior)
      (c := log (Fintype.card Q)) continuous_id (fun _ => continuous_const) ?_
    intro z a
    have hu := finite_entropy a.prior
    rw [abs_of_nonneg hu.1]
    exact hu.2.trans (le_mul_of_one_le_right (hu.1.trans hu.2) a.toSlots.one_le)
  simpa only [Function.comp_def,Experiment.left,Stock.of_eval,Experiment.priorEntropy] using!
    (hc.tendsto P.left).comp g.left

end Profiles
