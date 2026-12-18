module
public import Bethe.ReadPolicy

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

namespace Tree.Mask
variable {T : Tree} {D E : T.Mask}

theorem branch_congr (hh : ∀ v, ∀ i ∈ T.ports v, D.use v i ↔ E.use v i)
    (g : T.V → ℝ≥0∞) (r : ℕ) (v : T.V) (i : ℕ) :
    D.tree.branch g r v i = E.tree.branch g r v i := by
  induction r generalizing v i with
  | zero => rfl
  | succ r ih =>
    have hp : D.tree.ports v = E.tree.ports v := filter_congr (hh v)
    conv_lhs => erw [branch]
    conv_rhs => erw [branch]
    dsimp only
    erw [hp]
    congr 1
    exact sum_congr rfl fun j _ => ih (T.move v j) (T.back v j)

theorem bonus_congr (hh : ∀ v, ∀ i ∈ T.ports v, D.use v i ↔ E.use v i)
    (c : ℝ) (r : ℕ) (v : T.V) : D.tree.localBonus c r v = E.tree.localBonus c r v := by
  have hp : D.tree.ports v = E.tree.ports v := filter_congr (hh v)
  have he (g : T.V → ℝ≥0∞) : D.tree.ballMass g r v = E.tree.ballMass g r v := by
    erw [ballMass,ballMass,star,star,hp]
    congr 1
    exact sum_congr rfl fun j _ => branch_congr hh g r (T.move v j) (T.back v j)
  have hc : D.tree.count r v = E.tree.count r v := he _
  have hl : D.tree.load r v = E.tree.load r v := he _
  simp only [localBonus,hc,hl]

end Tree.Mask

namespace Model
open Graph Labels
variable {G : Graph} (M : Model G) (D : Scope) (B : Plan)
    {r k s : ℕ} {v u : G.V} {e f : G.E} {a : G.Dart} {w z : Sample G.E}

variable (U : Policy G.E Bool) {Q : Palette} {c W L : ℝ} {d : ℕ}


def localPoint (k : ℕ) (v : G.V) (w : Sample G.E) :=
  M.b v + (M.grove (active (U.output w))).localBonus M.c k v +
    G.star v (fun a => reward (M.w a.1) (U.p w a.1 true)) / 2

theorem point_read (k : ℕ) (w : Sample G.E) (v : G.V) :
    B.point (M.tags (pairUp w)) M.c k v = M.localPoint (M.byView B) k v w := by
  have he : ∀ v, ∀ i ∈ M.unroll.ports v,
      (B.mask (M.tags (pairUp w))).use v i ↔ (M.flags (active ((M.byView B).output w))).use v i := by
    intro x i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    rw [← mem_ports.mp ha]
    exact (M.view_fired B w a).trans flagged_num.symm
  have ht := Tree.Mask.bonus_congr he M.c k v
  have hh : M.unroll.star (B.pay (M.tags (pairUp w))) v =
      G.star v (fun a => reward (M.w a.1) ((M.byView B).p w a.1 true)) := by
    change (∑ i ∈ G.portSet v, B.pay (M.tags (pairUp w)) v i) = _
    erw [G.subtype_sum,Graph.star]
    refine sum_congr rfl fun a ha => ?_
    have h₀ := mem_ports.mp ha
    subst v
    change reward (M.portWeight (number a)) (B.prob (M.tags (pairUp w)) (G.src a) (number a)) = _
    rw [M.portWeight_num]
    erw [M.view_prob]
  exact congrArg₂ (· + ·) (congrArg (M.b v + ·) ht) (congrArg (· / 2) hh)

theorem local_meas (k : ℕ) (v : G.V) : Measurable (M.localPoint U k v) := by
  have hg := U.code.meas (fun y => (M.grove (active y)).localBonus M.c k v)
  apply (measurable_const.add hg).add
  apply Measurable.div_const
  refine Finset.measurable_fun_sum _ fun a _ => ?_
  have hh := U.meas a.1 true
  unfold reward h negMulLog;fun_prop

theorem avg_finite (ht : M.unroll.Exact Q) (hg : G.Clean (B.r+k+1)) (v : G.V) :
    B.avg M.unroll M.c k v = ∫ w, M.localPoint (M.byView B) k v w ∂labels G.E := by
  obtain ⟨a,ha,hh⟩ := M.tags_root Q.toPaint B.key (hg v)
  have hp := (split_preserves G.E).comp ha
  have hs : M.unroll.seeds.Exact Q := ⟨fun x => ht.1 x.1,fun x => ht.2 x.1⟩
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable (M.local_meas _ _ _).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact ((B.point_eq (c:=M.c) (X:=M.tags (z ∘ a)) (Y:=M.unroll.random) ht hs (hh z)).symm).trans
    (M.point_read B k (splitUp (z ∘ a)) v)

end Model
end
end Bethe
