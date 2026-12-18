module
public import Bethe.GWQuiet
public import Mathlib.Data.EReal.Operations

@[expose] public section
namespace Bethe.GW.Data
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {W c w : ℝ} (D : Data W) (hw : 0 ≤ w)

variable [D.Positive]

/-- Supremum over fixed laws distinct from the zero-message law.
The empty supremum is minus infinity. -/
def alternatives (c : ℝ) : EReal :=
  sSup {r | ∃ ξ : Law, D.R c ξ = ξ.μ ∧ ξ.μ ≠ quiet.μ ∧ r = (D.J c ξ : EReal)}

theorem alternative_le (hc : 0 < c) :
    D.alternatives c ≤ ((D.limitTree.bethe c + D.correction : ℝ) : EReal) := by
  apply sSup_le
  rintro _ ⟨ξ,he,_,rfl⟩
  exact EReal.coe_le_coe_iff.mpr ((D.rde_maximum hc).2 ⟨ξ,he,rfl⟩)

theorem attainment (hc : 0 < c) (h : D.J c quiet < D.limitTree.bethe c + D.correction) :
    ∃ ξ, D.R c ξ = ξ.μ ∧ ξ.μ ≠ quiet.μ ∧
      D.J c ξ = D.limitTree.bethe c + D.correction ∧
      D.alternatives c = (D.J c ξ : EReal) := by
  obtain ⟨ξ,he,hv,_⟩ := D.maximizing_law hc
  have hn : ξ.μ ≠ quiet.μ := by
    intro ht
    rw [Law.ext ht] at hv
    exact h.ne hv
  refine ⟨ξ,he,hn,hv,le_antisymm ?_ (le_sSup ⟨ξ,he,hn,rfl⟩)⟩
  rw [hv]
  exact D.alternative_le hc

theorem crossing_iff (hc : 0 < c) :
    ((D.activity hw).J c quiet : EReal) < (D.activity hw).alternatives c ↔
      0 < Excess.gap D.limitTree c w := by
  rw [D.activity_gap hw,sub_pos,D.quiet_value hw hc]
  constructor
  · intro h
    exact lt_of_add_lt_add_right (EReal.coe_lt_coe_iff.mp
      (h.trans_le ((D.activity hw).alternative_le hc)))
  intro h
  have hg := add_lt_add_left h (D.activity hw).correction
  have hh : (D.activity hw).J c quiet < (D.activity hw).limitTree.bethe c + (D.activity hw).correction :=
    (D.quiet_value hw hc).trans_lt hg
  obtain ⟨ξ,_,_,he,hv⟩ := (D.activity hw).attainment hc hh
  rw [hv,he]
  exact EReal.coe_lt_coe_iff.mpr hg

theorem maximizing_nonzero (hc : 0 < c) (h : 0 < Excess.gap D.limitTree c w) :
    ∃ ξ, (D.activity hw).R c ξ = ξ.μ ∧ ξ.μ ≠ quiet.μ ∧
      (D.activity hw).J c ξ = (D.activity hw).limitTree.bethe c + (D.activity hw).correction ∧
      (D.activity hw).alternatives c = ((D.activity hw).J c ξ : EReal) := by
  apply (D.activity hw).attainment hc
  rw [D.activity_gap hw,sub_pos] at h
  rw [D.quiet_value hw hc]
  exact add_lt_add_left h _

theorem crossing (hc : 0 < c) :
    (Excess.gap D.limitTree c w : EReal) =
      max 0 ((D.activity hw).alternatives c - ((D.activity hw).J c quiet : EReal)) := by
  rcases (Excess.nonnegative hc hw D.finite_mean).eq_or_lt with he|he
  · have hl := le_of_not_gt (mt (D.crossing_iff hw hc).mp (not_lt.mpr he.ge))
    rw [← he,EReal.coe_zero,max_eq_left]
    have hh := EReal.sub_le_sub hl (le_refl ((D.activity hw).J c quiet : EReal))
    simpa only [← EReal.coe_sub,sub_self,EReal.coe_zero] using hh
  obtain ⟨ξ,_,_,hv,ha⟩ := D.maximizing_nonzero hw hc he
  have hm := EReal.coe_le_coe_iff.mpr he.le
  rw [D.activity_gap hw] at hm ⊢
  rw [ha,hv,D.quiet_value hw hc,← EReal.coe_sub,add_sub_add_right_eq_sub]
  rw [EReal.coe_zero] at hm
  exact (max_eq_right hm).symm

/-- Infimum of activities for which a nonzero fixed law strictly beats
the zero message, with +∞ for the empty set. -/
def thresholdWeight (c : ℝ) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {a | ∃ ha : 0 < a,
    ((D.activity ha.le).J c quiet : EReal) < (D.activity ha.le).alternatives c})

theorem thresholdWeight_eq (hc : 0 < c) :
    D.thresholdWeight c = Excess.onset D.limitTree c := by
  unfold thresholdWeight Excess.onset
  congr 2
  ext a
  exact ⟨fun ⟨ha,h⟩ => ⟨ha,(D.crossing_iff ha.le hc).mp h⟩,
    fun ⟨ha,h⟩ => ⟨ha,(D.crossing_iff ha.le hc).mpr h⟩⟩

theorem phase (hc : 1 ≤ c) :
    (D.activity hw).limitTree.bethe c = (D.activity hw).limitTree.B₀ c ↔
      ENNReal.ofReal w ≤ D.thresholdWeight c := by
  rw [D.thresholdWeight_eq (zero_lt_one.trans_le hc),
    ← Excess.disordered hc D.finite_mean hw,D.activity_gap hw,sub_eq_zero]

end
end Bethe.GW.Data
