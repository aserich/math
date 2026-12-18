module
public import Bethe.GWNormalizer

@[expose] public section
namespace Bethe.GW.Branch
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree
variable {W c : ℝ} {D : Data W} [D.Positive] (B : Branch D)

variable (F : B.H → ℝ) (x : B.V → ℝ)

def term (c : ℝ) (v : B.V) (i : ℕ) :=
  contribution c (B.tree.w v i) (x v) (F (v.2 i).2)
def saving (c : ℝ) (v : B.V) (i : ℕ) :=
  pairLog c (B.tree.w v i) (B.outgoing F v i) (F (v.2 i).2)
def fee (v : B.V) (i : ℕ) := log (1+B.tree.w v i)

theorem fee_m : B.tree.Messages B.fee :=
  fun i => (measurable_const.add (B.tree.mw i)).log

theorem fee_range (v : B.V) (i : ℕ) : B.fee v i ∈ Set.Icc (0:ℝ) W :=
  ⟨log_nonneg (le_add_of_nonneg_right (B.tree.hw v i)),(log_le_sub_one_of_pos
    (add_pos_of_pos_of_nonneg one_pos (B.tree.hw v i))).trans
    (by rw [add_sub_cancel_left];exact B.bounded.2.2 v i)⟩

theorem fee_int : Integrable (B.tree.star B.fee) B.vertices :=
  B.tree.star_int B.finite B.fee_m
    (fun v i _ => (abs_of_nonneg (B.fee_range v i).1).trans_le (B.fee_range v i).2)

theorem fee_mean :
    (∫ v, B.tree.star B.fee v ∂B.vertices) = D.mean * ∫ w, log (1+w.val) ∂D.weights := by
  rw [B.average B.fee B.fee_m (fun v i _ => (B.fee_range v i).1)]
  have he : MeasurePreserving (fun a : B.Link => a.2.1.1) B.edges D.weights :=
    measurePreserving_fst.comp (measurePreserving_fst.comp measurePreserving_snd)
  rw [← expectation he (g:=fun w => log (1+w.val)) (measurable_const.add measurable_subtype_coe).log]
  exact congrArg (D.mean * ·) (integral_congr_ae (Eventually.of_forall fun a =>
    congrArg (fun z : B.Arm => log (1+z.1.1.val)) (B.at_port a.1 a.2.1 a.2.2)))

variable {B F x}

namespace Process
variable (h : B.Process F c)
include h

theorem term_m (hx : B.tree.Trial c x) : B.tree.Messages (B.term F x c) := by
  intro i
  have hm := h.meas.comp (B.marm i).snd
  have hw := B.tree.mw i
  have hs := hm.exp.div (hm.exp.add (measurable_const (a:=c)))
  exact (measurable_const.add ((hw.mul (measurable_const.sub hs)).div measurable_const)).log.add
    (hx.meas.mul ((((measurable_const.add hw).mul hm.exp).add measurable_const).div
      ((hm.exp.add measurable_const).add hw)).log)

theorem term_range (hc : 0 < c) (hx : B.tree.Trial c x) (v : B.V) (i : ℕ) :
    B.term F x c v i ∈ Set.Icc (0:ℝ) W :=
  let he := contribution_bound hc (B.tree.hw v i) (hx.unit hc v) (h.nn (v.2 i).2)
  ⟨he.1,he.2.trans (B.bounded.2.2 v i)⟩

theorem term_int (hc : 0 < c) (hx : B.tree.Trial c x) :
    Integrable (B.tree.star (B.term F x c)) B.vertices :=
  B.tree.star_int B.finite (h.term_m hx) fun v i _ =>
    (abs_of_nonneg (h.term_range hc hx v i).1).trans_le (h.term_range hc hx v i).2

theorem flip_int (hc : 0 < c) (hx : B.tree.Trial c x) :
    Integrable (B.tree.star (B.tree.flip (B.term F x c))) B.vertices :=
  B.tree.star_int B.finite (B.tree.mflip (h.term_m hx)) fun v i _ =>
    let he := h.term_range hc hx (B.move v i) (B.back v i)
    (abs_of_nonneg he.1).trans_le he.2

theorem saving_m : B.tree.Messages (B.saving F c) :=
  fun i => (pairLog_m c).comp ((h.meas.comp (B.mown i)).prodMk
    ((B.marm i).fst.fst.prodMk (h.meas.comp (B.marm i).snd)))

theorem saving_range (hc : 0 < c) (v : B.V) (i : ℕ) :
    B.saving F c v i ∈ Set.Icc (0:ℝ) W :=
  let he := pair_bound hc (B.tree.hw v i) (h.nn (B.own v i)) (h.nn (v.2 i).2)
  ⟨he.1,he.2.trans (B.bounded.2.2 v i)⟩

theorem saving_int (hc : 0 < c) :
    Integrable (B.tree.star (B.saving F c)) B.vertices :=
  B.tree.star_int B.finite h.saving_m fun v i _ =>
    (abs_of_nonneg (h.saving_range hc v i).1).trans_le (h.saving_range hc v i).2

theorem saving_mean (hc : 0 < c) :
    (∫ v, B.tree.star (B.saving F c) v ∂B.vertices) =
    D.mean * ∫ a, pairLog c a.2.1 a.1 a.2.2 ∂D.pairLaw h.law := by
  rw [B.average _ h.saving_m (fun v i _ => (h.saving_range hc v i).1),
    ← expectation h.pair (pairLog_m c)]
  refine congrArg (D.mean * ·) (integral_congr_ae (Eventually.of_forall fun a => ?_))
  change pairLog c ((B.attach a.1 a.2.1 a.2.2).2 (B.port a.1)).1.1
    (F (B.own (B.attach a.1 a.2.1 a.2.2) (B.port a.1)))
    (F ((B.attach a.1 a.2.1 a.2.2).2 (B.port a.1)).2) = _
  rw [at_port,own_attach]

end Process

end
end Bethe.GW.Branch
