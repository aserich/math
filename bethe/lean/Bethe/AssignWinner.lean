module
public import Bethe.Assign

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


namespace Law
variable (L : Law c W)

theorem msites : Measurable (sites (c:=c) (W:=W)) :=
  meas_select (f:=fun (r : Root c W) i => sites (r.1,i))
    (fun i => (meas_site c (mb i) (mx i)).comp measurable_fst) measurable_snd

theorem mbonds (hc : 0 < c) : Measurable (bonds (c:=c) (W:=W)) := by
  refine meas_select (f:=fun (r : Root c W) i => bonds (r.1,i)) (fun i => ?_) measurable_snd
  exact (meas_sum (mnear i) fun j => meas_K hc (mw i j) (mx i) (mx j)
    (fun a => (a.hw _ _).1) (fun a => (a.hx _).unit hc)
    (fun a => (a.hx _).unit hc)).comp measurable_fst

theorem assign_losses (hc : 0 < c) (X : Assign c W)
    {g : L.tree.V → ℝ} (hg : L.tree.Trial c g)
    (hx : ∀ a z i, g (a.seen z i) = X.val a i) :
    Tree.edgeLoss L.tree.μ (L.tree.star (L.tree.edge c g)) =
      Tree.edgeLoss (X.applyLaw hc L).μ bonds := by
  have he (a : Net c W) (z : Hue) (i : ℕ) :
      L.tree.star (L.tree.edge c g) (a.seen z i) = bonds (X.put a,i) := by
    change (∑ p ∈ (a.near i).image (a.rank z i),
      K c (a.weight z i p) (g (a.seen z i)) (g (a.seen z (a.step z i p)))) = _
    rw [sum_image (a.rank_inj z i)]
    refine sum_congr rfl fun j hj => ?_
    change j ∈ a.near i at hj
    erw [weight_rank z hj,step_rank z hj,hx,hx]
    rfl
  have hm := L.tree.mstar (hg.edge_m hc)
  let A (r : Root c W) := ENNReal.ofReal (-(bonds r/2))
  have ha : Measurable A := ((mbonds hc).div_const 2).neg.ennreal_ofReal
  have hp : MeasurePreserving X.decorate L.μ (X.applyLaw hc L).μ := ⟨X.mdecorate hc,rfl⟩
  refine (L.expect_nn (f:=fun s => A (X.decorate s)) ((hm.div_const 2).neg.ennreal_ofReal)
    ?_).trans (hp.lintegral_comp ha)
  intro a z i
  exact congrArg (fun r : ℝ => ENNReal.ofReal (-(r/2))) (he a z i)

theorem change_objective (hc : 0 < c) (X : Assign c W)
    {g : L.tree.V → ℝ} (hg : L.tree.Trial c g)
    (hx : ∀ a z i, g (a.seen z i) = X.val a i) :
    (X.applyLaw hc L).objective = L.tree.extended c g := by
  have h1 : (∫ v, L.tree.vertex c g v ∂L.tree.μ) = ∫ s, sites s ∂(X.applyLaw hc L).μ := by
    refine (L.expect (f:=fun s => sites (X.decorate s)) hg.vertex_m ?_).trans
      (integral_map (X.mdecorate hc).aemeasurable msites.aestronglyMeasurable).symm
    intro a z i
    exact congrArg (site c (a.b i)) (hx a z i)
  unfold Tree.extended objective Tree.extendedPair
  rw [h1,L.assign_losses hc X hg hx]

theorem limits_same {T : Tree} {v u : T.V} {F : ℕ → Tree.Rule c}
    (hh : ∀ n, (F n).run T v = (F n).run T u) :
    Tree.Rule.limit F T v = Tree.Rule.limit F T u := by
  unfold Tree.Rule.limit Tree.upper Tree.tops
  apply iInf_congr
  intro r
  apply iSup_congr
  intro k
  induction k generalizing r with
  | zero => exact hh _
  | succ k ih => exact congrArg₂ (· ⊔ ·) (hh r) (ih (r+1))

def choose (F : ℕ → Tree.Rule c) : Assign c W where
  val a i := Tree.Rule.limit F L.tree (a.seen 0 i)
  ok a i := (Tree.Rule.trial_limit F L.tree).ok (a.seen 0 i)
  meas i := (Tree.Rule.trial_limit F L.tree).meas.comp
    ((mseen i).comp (measurable_id.prodMk measurable_const))
  agree := by
    intro a b i j h
    have hh (n : ℕ) : (F n).run L.tree (a.seen 0 i) = (F n).run L.tree (b.seen 0 j) :=
      (F n).agree ((L.code_eq _ _ _ _ _).symm.trans ((h _ _).trans (L.code_eq _ _ _ _ _)))
    exact limits_same (T:=L.tree) (F:=F) hh

theorem chosen (F : ℕ → Tree.Rule c) (a : Net c W) (z : Hue) (i : ℕ) :
    Tree.Rule.limit F L.tree (a.seen z i) = (L.choose F).val a i := by
  have hh (n : ℕ) : (F n).run L.tree (a.seen z i) = (F n).run L.tree (a.seen 0 i) :=
    (F n).agree ((L.code_eq _ _ _ _ _).symm.trans (L.code_eq _ _ _ _ _))
  exact limits_same (T:=L.tree) (F:=F) hh

end Law
end
end Bethe.Net
