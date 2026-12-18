module
public import Bethe.WordPresentation
public import Bethe.GWMaximum

@[expose] public section
namespace Bethe.GW
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree Bethe.Tree.Numbering
variable {W c : ℝ} {D : Data W} [D.Positive] {ξ : Law}


def triple (a : Net c W) (i j : ℕ) : ℝ × Mark W × ℝ :=
  (a.u i j,⟨a.w i j,a.hw i j⟩,a.u j i)

theorem mtriple (i j : ℕ) : Measurable fun a : Net c W => triple a i j :=
  (Net.mu i j).prodMk (((Net.mw i j).subtype_mk).prodMk (Net.mu j i))

def incident (g : ℝ × Mark W × ℝ → ℝ≥0∞) (r : Net.Root c W) :=
  ∑ j ∈ r.1.near r.2, g (triple r.1 r.2 j)

theorem mincident {g : ℝ × Mark W × ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (incident (c:=c) g) :=
  meas_select (f:=fun (r : Net.Root c W) i => incident g (r.1,i))
    (fun i => (meas_sum (Net.mnear i) fun j => hg.comp (mtriple _ j)).comp measurable_fst)
    measurable_snd

/-- Under incidence bias, the pair of opposite messages and the
joining weight have the product law ξ ⊗ W ⊗ ξ. -/
def EdgeLaw (D : Data W) (L : Net.Law c W) (ξ : Law) :=
  ∀ g : ℝ × Mark W × ℝ → ℝ≥0∞, Measurable g →
  (∫⁻ v, incident g v ∂L.μ) = ENNReal.ofReal D.mean * ∫⁻ p, g p ∂D.pairLaw ξ

namespace Branch.Process
variable {B : Branch D} {F : B.H → ℝ} (h : B.Process F c)
    {x : B.V → ℝ} (hx : B.tree.Trial c x)

def decorated : Tree.Numbering.Data B.tree c W :=
  ⟨B.bounded,x,hx,B.outgoing F,h.solves.meas⟩

theorem edge_at (v : B.V) {i : ℕ} (hi : i ∈ B.tree.ports v) :
    triple ((h.decorated hx).net v) (idx []) (idx [i]) =
    (B.outgoing F v i,(v.2 i).1.1,F (v.2 i).2) := by
  let A := h.decorated hx
  have hn : step B.tree v [] i = [i] := by simp [step,itinerary,avoids]
  obtain ⟨_,he,hb⟩ := step_laws (T:=B.tree) (v:=v) (l:=[]) trivial hi
  rw [hn] at he hb
  have ho := A.u_idx v [] i
  have hw := A.w_idx v [] i
  have hu := A.u_idx v [i] (B.tree.back (B.tree.arrival v []) i)
  rw [hn] at ho hw
  rw [hb,he] at hu
  exact Prod.ext ho (Prod.ext (Subtype.ext hw) (hu.trans (B.incoming F v i)))

theorem edge_law : EdgeLaw D (h.decorated hx).law h.law := by
  intro g hg
  rw [← (h.decorated hx).sample.lintegral_comp (mincident hg)]
  let f (v : B.V) (i : ℕ) := g (B.outgoing F v i,(v.2 i).1.1,F (v.2 i).2)
  have hm (i : ℕ) : Measurable (fun v => f v i) :=
    hg.comp ((h.meas.comp (B.mown i)).prodMk
      ((B.marm i).fst.fst.prodMk (h.meas.comp (B.marm i).snd)))
  refine Eq.trans ?_ ((B.incidence f hm).trans ?_)
  · refine lintegral_congr fun v => ?_
    unfold incident Tree.Numbering.Data.root
    rw [Tree.Numbering.Data.center,sum_image idx_inj.injOn]
    exact sum_congr rfl fun i hi => congrArg g (h.edge_at hx v hi)
  rw [← h.pair.lintegral_comp hg]
  refine congrArg (_*·) (lintegral_congr fun a => ?_)
  simp only [Branch.observe,f,Branch.outgoing,Branch.at_port,Branch.own_attach]

end Branch.Process

end
end Bethe.GW
