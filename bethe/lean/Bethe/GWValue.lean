module
public import Bethe.GWTerms

@[expose] public section
namespace Bethe.GW.Branch
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree
variable {W c : ℝ} {D : Data W} [D.Positive] (B : Branch D)

variable {F : B.H → ℝ} {x : B.V → ℝ}

variable {B}

namespace Process
variable (h : B.Process F c)
    (hc : 0 < c) (hx : B.tree.Trial c x) (hb : B.tree.BP c x (B.outgoing F))
include h hc hx hb

theorem site_mean :
    (∫ z, siteLog c z.1 z.2 ∂D.receivers h.law) =
    (∫ v, B.tree.vertex c x v ∂B.vertices) + ∫ v, B.tree.star (B.term F x c) v ∂B.vertices := by
  rw [← expectation h.sites (siteLog_m c),← integral_add (hx.vertex_int hc B.bounded) (h.term_int hc hx)]
  apply integral_congr_ae
  filter_upwards [hb.root] with v hv
  have he : x v = spin c (v.1.2.val +
      ∑ j ∈ range v.1.1, g c (B.row F v.2 j).1 (B.row F v.2 j).2) := by
    refine hv.trans (congrArg (spin c) ?_)
    exact congrArg (v.1.2.val + ·) (sum_congr rfl fun j _ => B.receive F c v j)
  exact site_identity hc v.1 (B.row F v.2) he

omit h hx in
theorem edge_sum :
    ∀ᵐ v ∂B.vertices, B.tree.star (B.tree.edge c x) v =
    B.tree.star (B.term F x c) v + B.tree.star (B.tree.flip (B.term F x c)) v -
      B.tree.star (B.saving F c) v - B.tree.star B.fee v := by
  have hh : ∀ᵐ v ∂B.vertices, ∀ i ∈ B.tree.ports v,
      x v = spin c (B.outgoing F v i + g c (B.tree.w v i) (F (v.2 i).2)) := by
    filter_upwards [hb.root,hb.solved.balance] with v hv hs i hi
    have hu := hs i hi
    rw [B.receive] at hu
    exact hv.trans (congrArg (spin c) hu.symm)
  filter_upwards [hh,B.tree.ae_move hh] with v hv hm
  unfold Tree.star
  rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hy := hm i hi _ (B.tree.incidence v i hi)
  have he : F ((B.tree.move v i).2 (B.tree.back v i)).2 = B.outgoing F v i :=
    congrArg (fun z : B.Arm => F z.2) (B.opposite v i)
  change x (B.tree.move v i) = spin c (B.outgoing F (B.tree.move v i) (B.tree.back v i) +
    g c (B.tree.w (B.tree.move v i) (B.tree.back v i)) (F ((B.tree.move v i).2 (B.tree.back v i)).2)) at hy
  rw [B.tree.same v i hi,he] at hy
  change x (B.tree.move v i) = spin c (B.tree.flip (B.outgoing F) v i +
    g c (B.tree.w v i) (B.outgoing F v i)) at hy
  rw [B.incoming] at hy
  unfold Tree.flip term
  rw [B.tree.same v i hi,he]
  exact edge_identity hc (B.tree.hw v i) (hv i hi) hy

theorem edge_mean :
    (∫ v, B.tree.star (B.tree.edge c x) v ∂B.vertices) =
    2 * (∫ v, B.tree.star (B.term F x c) v ∂B.vertices) -
      D.mean * (∫ a, pairLog c a.2.1 a.1 a.2.2 ∂D.pairLaw h.law) -
      D.mean * ∫ w, log (1+w.val) ∂D.weights := by
  have h₁ := h.term_int hc hx
  have h₂ := h.flip_int hc hx
  have h₃ := h.saving_int hc
  have ht := B.tree.transport_pos (B.term F x c) (h.term_m hx) (fun v i _ =>
    (h.term_range hc hx v i).1)
  have hi : Integrable (fun v => B.tree.star (B.term F x c) v +
      B.tree.star (B.tree.flip (B.term F x c)) v) B.vertices := h₁.add h₂
  erw [integral_congr_ae (edge_sum hc hb),integral_sub (hi.sub h₃) B.fee_int,
    integral_sub hi h₃,integral_add h₁ h₂,h.saving_mean hc,B.fee_mean]
  erw [← ht,two_mul]

/-- Evaluation with the original edge convention. -/
theorem value :
    D.J c h.law = B.tree.value c x + D.correction := by
  rw [Data.J,Data.correction,h.site_mean hc hx hb]
  unfold Tree.value Tree.utility
  erw [integral_add (hx.vertex_int hc B.bounded) ((hx.edge_int hc B.bounded B.finite).div_const 2),
    integral_div]
  erw [h.edge_mean hc hx hb]
  ring

end Process

variable (B)

theorem attains (hc : 0 < c) :
    B.tree.bethe c + D.correction ∈ D.levels c := by
  obtain ⟨F,hF,hb⟩ := B.maximizing_process hc
  have hg := (selector_greatest hc B.bounded).1
  refine ⟨hF.law,hF.fixed,?_⟩
  rw [hF.value hc hg.1 hb,hg.value hc B.bounded B.finite,bethe_eq hc B.bounded]

theorem Process.le (hc : 0 < c) (h : B.Process F c) :
    D.J c h.law ≤ B.tree.bethe c + D.correction := by
  obtain ⟨x,hx,hb⟩ := h.admissible hc
  rw [h.value hc hx hb,bethe_eq hc B.bounded]
  exact add_le_add_left (((hx.achieves_iff hc B.bounded B.finite).mpr le_rfl).le hx hc B.bounded) _

end
end Bethe.GW.Branch
