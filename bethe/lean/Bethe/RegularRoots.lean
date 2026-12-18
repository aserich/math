module
public import Bethe.RegularShape
public import Bethe.RegularMaximum

@[expose] public section
namespace Bethe.Regular
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c d w v h y u r s t a b : ℝ}


structure Signs (d c w h : ℝ) : Prop where
  left : ∀ t, 0 < t → t < h → defect d c w t < 0
  middle : ∀ t, h < t → t < 2*h → 0 < defect d c w t
  right : ∀ t, 2*h < t → defect d c w t < 0
  at_zero : slope d c w 0 < 0
  at_top : slope d c w (2*h) < 0

/-- Two applications of Rolle's theorem and the single turning point
of the reduced slope suffice. This also proves simplicity. -/
theorem three_roots (hd : 1 < d) (hh : 0 < h) (h1 : defect d c w h = 0)
    (h2 : defect d c w (2*h) = 0) : Signs d c w h := by
  obtain ⟨a,⟨ha,ha'⟩,hea⟩ := slope_between hh ((defect_zero d c w).trans h1.symm)
  obtain ⟨b,⟨hb,hb'⟩,heb⟩ := slope_between (show h < 2*h by linarith) (h1.trans h2.symm)
  obtain ⟨hl,hm,hr⟩ := slope_signs hd (ha'.trans hb) hea heb
  refine ⟨?_,?_,?_,hl _ ha,hr _ hb'⟩
  · intro t ht ht'
    rcases le_total t a with h|h
    · exact (defect_drop ht (fun x _ hx => hl _ (hx.trans_le h))).trans_eq (defect_zero d c w)
    exact (defect_rise ht' (fun x hx hy => hm _ (h.trans_lt hx) (hy.trans hb))).trans_eq h1
  · intro t ht ht'
    rcases le_total t b with k|k
    · exact h1.symm.trans_lt (defect_rise ht (fun x hx hy => hm _ (ha'.trans hx) (hy.trans_le k)))
    exact h2.symm.trans_lt (defect_drop ht' (fun x hx _ => hr _ (k.trans_lt hx)))
  intro t ht
  exact (defect_drop ht (fun x hx _ => hr _ (hb'.trans hx))).trans_eq h2

theorem Signs.strict (hs : Signs d c w h) (hd : 1 < d) (hc : 0 < c) (hw : 0 ≤ w)
    (he : phi d c w (2*h) = phi d c w 0) (ht : 0 < t) (hn : t ≠ 2*h) :
    phi d c w t < phi d c w 0 := by
  rcases le_or_gt t h with k|k
  · exact phi_decr hd hc hw ht fun v hv => hs.left _ hv.1 (hv.2.trans_le k)
  rcases lt_or_gt_of_ne hn with h'|h'
  · exact (phi_incr hd hc hw h' (fun v hv => hs.middle _ (k.trans hv.1) hv.2)).trans_eq he
  exact (phi_decr hd hc hw h' (fun v hv => hs.right _ hv.1)).trans_eq he

theorem Signs.zero (hs : Signs d c w h) (hd : 1 < d) (hc : 0 < c) (hw : 0 ≤ w)
    (he : phi d c w (2*h) = phi d c w 0) : Opt d c w 0 := by
  refine ⟨le_rfl,fun t ht => ?_⟩
  rcases ht.eq_or_lt with rfl|ht
  · exact le_rfl
  by_cases hn : t = 2*h
  · rw [hn,he]
  exact (hs.strict hd hc hw he ht hn).le

theorem Signs.opt_iff (hs : Signs d c w h) (hd : 1 < d) (hc : 0 < c) (hw : 0 ≤ w)
    (hh : 0 < h) (he : phi d c w (2*h) = phi d c w 0) :
    Opt d c w t ↔ t = 0 ∨ t = 2*h := by
  have hz := hs.zero hd hc hw he
  refine ⟨fun ht => ?_,?_⟩
  · by_cases hn : t = 2*h
    · exact Or.inr hn
    exact Or.inl (eq_of_le_of_not_lt (by
      by_contra! h
      exact (ht.2 _ le_rfl).not_gt (hs.strict hd hc hw he h hn)) ht.1.not_gt)
  rintro (rfl|rfl)
  · exact hz
  exact ⟨by positivity, fun a ha => (hz.2 a ha).trans_eq he.symm⟩

end
end Bethe.Regular
