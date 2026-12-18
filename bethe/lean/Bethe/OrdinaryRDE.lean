module
public import Bethe.WordPalm
public import Bethe.ConfigurationRDE
public import Bethe.IsolatedLimit
public import Bethe.Normalization
public import Bethe.GWThreshold

@[expose] public section
namespace Bethe.GW
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree Bethe.Tree.Numbering
variable {W c : ℝ} {D : Data W} [D.Positive] {ξ : Law}


namespace Data

/-- Root degree with its field, independent forward branches, and
independent weights, as a law of numbered ordinary trees. -/
def rooted (D : Data W) [D.Positive] (hc : 0 < c) : Net.Law c W :=
  ordinary hc D.branches.bounded

theorem rooted_value (hc : 0 < c) :
    (D.rooted hc).bethe = (D.limitTree.bethe c : EReal) :=
  ordinary_value hc D.branches.bounded

/-- A fixed law of the independent-branch recursion generates a
jointly unimodular decoration of the prescribed tree. In the actual
sampled network the equations hold at *every* vertex almost surely. -/
theorem realize (hc : 0 < c) (h : D.R c ξ = ξ.μ) :
    ∃ L : Net.Law c W, Net.SameUnderlying hc L.μ (D.rooted hc).μ ∧
      L.BP ∧ EdgeLaw D L ξ ∧ L.objective = ((D.J c ξ - D.correction : ℝ) : EReal) := by
  obtain ⟨B,F,hF,hs,rfl⟩ := decoration hc h
  obtain ⟨x,hx,hb⟩ := hF.admissible hc
  let A := hF.decorated hx
  have he : A.law.tree.Same (D.rooted hc).tree :=
    (A.same.trans hs).trans (ordinary_same hc D.branches.bounded).symm
  refine ⟨A.law,(Net.Law.same_iff_underlying hc).mp ((A.law.same_iff _).mpr he),
    A.cavity hb,hF.edge_law hx,?_⟩
  rw [hF.value hc hx hb,add_sub_cancel_right,A.objective hc]
  exact hx.extended_eq hc B.bounded (hx.edge_int hc B.bounded B.finite)

/-- Equation (6.3) and an attaining decoration with independent
messages on the two sides of the typical edge. -/
theorem prescription (D : Data W) [D.Positive] (hc : 0 < c) :
    ∃ (ξ : Law) (L : Net.Law c W),
      D.R c ξ = ξ.μ ∧ IsGreatest (D.levels c) (D.J c ξ) ∧
      Net.SameUnderlying hc L.μ (D.rooted hc).μ ∧ L.BP ∧ EdgeLaw D L ξ ∧
      IsGreatest (D.rooted hc).decorations L.objective ∧
      L.objective + (D.correction:EReal) = (D.J c ξ : EReal) := by
  obtain ⟨ξ,he,hj,_⟩ := D.maximizing_law hc
  obtain ⟨L,hL,hb,hp,hk⟩ := realize hc he
  refine ⟨ξ,L,he,hj.symm ▸ D.rde_maximum hc,hL,hb,hp,?_⟩
  rw [hk,hj,add_sub_cancel_right,← EReal.coe_add]
  have hs := ((D.rooted hc).maxima hc).1
  have hsame : (D.rooted hc).tree.Same D.limitTree := ordinary_same hc D.branches.bounded
  rw [hsame.bethe] at hs
  exact ⟨hs,rfl⟩

theorem prescribed_limit {G : ℕ → Graph} {M : ∀ n, Model (G n)}
    (hc : 0 < c) (hp : ∀ n, (M n).c = c) (hb : ∀ n, (M n).Marks W)
    (h : Net.WeakBalls M (D.rooted hc).μ hc D.cap) (hi : DegreeUI G) :
    ∃ ξ : Law, D.R c ξ = ξ.μ ∧ IsGreatest (D.levels c) (D.J c ξ) ∧
      Tendsto (fun n => (M n).original) atTop (𝓝 (D.J c ξ)) := by
  have hi' : Tree.UI (fun n => (M n).unroll) := by
    simpa only [Tree.UI,DegreeUI,Model.graph_high] using hi
  have hs := ((ordinary_iff hc D.branches.bounded).mp h).sequence hp hb D.branches.bounded
  obtain ⟨ξ,he,hu,hl⟩ := hs.rde hi'
  refine ⟨ξ,he,⟨⟨_,he,rfl⟩,?_⟩,hl⟩
  rintro _ ⟨η,hη,rfl⟩
  exact hu η hη

theorem configuration {C : ℕ → CM.Config} (h : CM.Empirical C D) (K : CM.Fields D)
    (hc : 0 < c) :
    ∃ ξ : Law, D.R c ξ = ξ.μ ∧ IsGreatest (D.levels c) (D.J c ξ) ∧
      (D.rooted hc).bethe + (D.correction:EReal) = (D.J c ξ:EReal) ∧
      CM.InMean C K hc (D.J c ξ) ∧ CM.InProbability C K hc (D.J c ξ) := by
  obtain ⟨ξ,he,hj,hu,hm,hp⟩ := h.configuration_model K hc
  refine ⟨ξ,he,⟨⟨_,he,rfl⟩,?_⟩,?_,hm,hp⟩
  · rintro _ ⟨η,hη,rfl⟩
    exact hu η hη
  rw [rooted_value,hj,EReal.coe_add]

end Data

end
end Bethe.GW
