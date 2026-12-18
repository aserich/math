module
public import Bethe.RawEquality
public import Bethe.LawUniqueness

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


namespace Law
variable (L : Law c W) {t : ℝ}

/-- The displayed objective in a uniform positive field. Only the site
term changes. The edge contribution may be negative infinity. -/
def tilted (t : ℝ) :=
  Tree.extendedPair L.μ (fun r => site c (r.1.b r.2 + t) (r.1.x r.2)) bonds

def scores (t : ℝ) := {z | ∃ M : Law c W, L.Same M ∧ z = M.tilted t}

theorem tilted_eq (hc : 0 < c) (ht : 0 ≤ t) :
    L.tilted t = (L.tree.field t ht).extended c State.shade := by
  have he : Measurable (L.tree.star (L.tree.edge c State.shade)) :=
    L.tree.mstar (L.shade.edge_m hc)
  have hh : Tree.edgeLoss L.tree.μ (L.tree.star (L.tree.edge c State.shade)) =
      Tree.edgeLoss L.μ bonds := by
    exact L.expect_nn (f:=fun r => ENNReal.ofReal (-(bonds r/2)))
      ((he.div_const 2).neg.ennreal_ofReal)
      (fun a z i => congrArg (fun y : ℝ => ENNReal.ofReal (-(y/2))) (L.bond_sum a z i))
  refine Eq.symm (congrArg₂ (fun (v : ℝ) (s : ℝ≥0∞) => (v:EReal) - s) ?_ hh)
  exact L.expect ((L.shade.field ht).vertex_m) (fun _ _ _ => rfl)

theorem tilted_change (hc : 0 < c) (ht : 0 ≤ t) (X : Assign c W)
    {g : L.tree.V → ℝ} (hg : L.tree.Trial c g)
    (hx : ∀ a z i, g (a.seen z i) = X.val a i) :
    (X.applyLaw hc L).tilted t = (L.tree.field t ht).extended c g := by
  let A (r : Root c W) := site c (r.1.b r.2 + t) (r.1.x r.2)
  have hA : Measurable A :=
    meas_select (f:=fun (r : Root c W) i => A (r.1,i))
      (fun i => (meas_site c ((mb i).add measurable_const) (mx i)).comp measurable_fst) measurable_snd
  have h₁ : (∫ v, (L.tree.field t ht).vertex c g v ∂L.tree.μ) = ∫ s, A s ∂(X.applyLaw hc L).μ := by
    refine (L.expect (f:=fun s => A (X.decorate s)) (hg.field ht).vertex_m ?_).trans
      (integral_map (X.mdecorate hc).aemeasurable hA.aestronglyMeasurable).symm
    intro a z i
    exact congrArg (site c (a.b i + t)) (hx a z i)
  exact Eq.symm (congrArg₂ (fun (v : ℝ) (s : ℝ≥0∞) => (v:EReal) - s) h₁ (L.assign_losses hc X hg hx))

theorem positive_maximum (hc : 0 < c) (ht : 0 ≤ t) :
    IsGreatest (L.scores t) (L.tree.curve c t : EReal) := by
  rw [Tree.curve_field _ _ ht]
  obtain ⟨F,hF⟩ := Tree.deterministic_extended hc (L.tree.field_bounded L.bounded ht)
  let H := fun n => (F n).shift ht
  obtain ⟨_,_,he,_⟩ := hF _ (.refl _) (L.tree.field_bounded L.bounded ht)
  let X := L.choose H
  refine ⟨⟨_,X.same hc L,((L.tilted_change hc ht X (Tree.Rule.trial_limit H L.tree)
    (L.chosen H)).trans he).symm⟩,?_⟩
  rintro z ⟨M,h,rfl⟩
  rw [M.tilted_eq hc ht,(((L.same_iff M).mp h).field ht).bethe c]
  exact (M.shade.field ht).extended_le hc (M.tree.field_bounded M.bounded ht)

def curve (t : ℝ) := (sSup (L.scores (max t 0))).toReal

theorem curve_eq (hc : 0 < c) : L.curve = L.tree.curve c := by
  funext t
  rw [curve,(L.positive_maximum hc (le_max_right t 0)).csSup_eq,EReal.toReal_coe,
    Tree.curve_field _ _ (le_max_right t 0)]
  rfl

end Law
end
end Bethe.Net
