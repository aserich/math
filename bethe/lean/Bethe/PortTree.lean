module
public import Bethe.PortBalance
public import Bethe.ExtendedVariational

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


namespace Law
variable (L : Law c W)

def tree : Tree where
  V := State c W
  μ := L.states
  ports := State.links
  move := State.shift
  back := State.undo
  b := State.field
  w := State.bond
  mp := State.mlinks
  mm := State.mshift
  mr := State.mundo
  mb := State.mfield
  mw := State.mbond
  hb v := (v.basics 0).1.1
  hw v p := (v.basics p).2.1.1
  incidence v p hp := (v.returns p hp).1
  reverse v p hp := (v.returns p hp).2.1
  twice v p hp := (v.returns p hp).2.2.1
  same v p hp := (v.returns p hp).2.2.2
  balance _ hf := L.balance hf

theorem bounded : L.tree.Bounded W := by
  obtain ⟨v,_⟩ := (show ∀ᵐ _ ∂L.states, True from Eventually.of_forall fun _ => trivial).exists
  have h := (v.basics 0).1
  exact ⟨h.1.trans h.2,fun v => (State.basics v 0).1.2,fun v p => (State.basics v p).2.1.2⟩

theorem shade : L.tree.Trial c State.shade :=
  ⟨State.mshade,fun v => (State.basics v 0).2.2⟩

theorem expect {g : State c W → ℝ} {f : Root c W → ℝ}
    (hg : Measurable g) (he : ∀ a z i, g (a.seen z i) = f (a,i)) :
    (∫ v, g v ∂L.states) = ∫ s, f s ∂L.μ := by
  have hf : Measurable f := by
    have e : f = fun r => g (draw (r,0)) := funext fun r => (he r.1 0 r.2).symm
    rw [e]
    exact hg.comp (mdraw.comp (measurable_id.prodMk measurable_const))
  have ht : MeasurePreserving Prod.fst (L.μ.prod colors) L.μ := measurePreserving_fst
  rw [states,integral_map mdraw.aemeasurable hg.aestronglyMeasurable]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun r => he r.1.1 r.2 r.1.2)) ?_
  exact (integral_map ht.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (by rw [ht.map_eq])

theorem expect_nn {g : State c W → ℝ≥0∞} {f : Root c W → ℝ≥0∞}
    (hg : Measurable g) (he : ∀ a z i, g (a.seen z i) = f (a,i)) :
    (∫⁻ v, g v ∂L.states) = ∫⁻ s, f s ∂L.μ := by
  have hf : Measurable f := by
    have e : f = fun r => g (draw (r,0)) := funext fun r => (he r.1 0 r.2).symm
    rw [e]
    exact hg.comp (mdraw.comp (measurable_id.prodMk measurable_const))
  have ht : MeasurePreserving Prod.fst (L.μ.prod colors) L.μ := measurePreserving_fst
  rw [← L.sample.lintegral_comp hg,← ht.lintegral_comp hf]
  exact lintegral_congr fun r => he r.1.1 r.2 r.1.2

def sites (s : Root c W) := site c (s.1.b s.2) (s.1.x s.2)
def bonds (s : Root c W) := ∑ j ∈ s.1.near s.2, K c (s.1.w s.2 j) (s.1.x s.2) (s.1.x j)
def objective := Tree.extendedPair L.μ sites bonds

theorem bond_sum (a : Net c W) (z : Hue) (i : ℕ) :
    L.tree.star (L.tree.edge c State.shade) (a.seen z i) = bonds (a,i) := by
  change (∑ p ∈ (a.near i).image (a.rank z i),
    K c (a.weight z i p) (a.x i) (a.x (a.step z i p))) = _
  rw [sum_image (a.rank_inj z i)]
  refine sum_congr rfl fun j hj => ?_
  rw [weight_rank z hj,step_rank z hj]

theorem objective_eq (hc : 0 < c) : L.tree.extended c State.shade = L.objective := by
  have he : Measurable (L.tree.star (L.tree.edge c State.shade)) :=
    L.tree.mstar (L.shade.edge_m hc)
  unfold Tree.extended objective Tree.extendedPair Tree.edgeLoss
  exact congrArg₂ (fun (t : ℝ) (s : ℝ≥0∞) => (t:EReal) - s)
    (L.expect L.shade.vertex_m (fun _ _ _ => rfl))
    (L.expect_nn ((he.div_const 2).neg.ennreal_ofReal)
      (fun a z i => by rw [L.bond_sum a z i]))

end Law
end
end Bethe.Net
