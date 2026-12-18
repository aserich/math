module
public import Bethe.Slots
public import Bethe.Seeds

@[expose] public section
namespace Bethe.GW
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

/-! The degree and field have a joint law. A distinguished incidence
is stored by counting the slots on its left and on its right. -/
abbrev Mark (W : ℝ) := Set.Icc (0:ℝ) W
abbrev Site (W : ℝ) := ℕ × Mark W
abbrev Tip (W : ℝ) := (ℕ × ℕ) × Mark W
abbrev Bond (W : ℝ) := Mark W × ℝ

structure Data (W : ℝ) where
  cap : 0 ≤ W
  sites : Measure (Site W)
  weights : Measure (Mark W)
  [siteProb : IsProbabilityMeasure sites]
  [weightProb : IsProbabilityMeasure weights]
  finite : Integrable (fun z => (z.1:ℝ)) sites

attribute [instance] Data.siteProb Data.weightProb

variable {W c : ℝ} (D : Data W)

def point (i : ℕ) (s : Site W) : Tip W := ((i,s.1-i-1),s.2)
def root (t : Tip W) : Site W := (t.1.1 + t.1.2 + 1,t.2)
def slot (t : Tip W) := t.1.1

@[fun_prop] theorem mpoint (i : ℕ) : Measurable (point (W:=W) i) :=
  (measurable_const.prodMk (meas_discrete (fun n => n-i-1) measurable_fst)).prodMk measurable_snd

@[fun_prop] theorem mroot : Measurable (root (W:=W)) :=
  (meas_discrete (fun p : ℕ × ℕ => p.1 + p.2 + 1) measurable_fst).prodMk measurable_snd

@[fun_prop] theorem mslot : Measurable (slot (W:=W)) := measurable_fst.fst

theorem slot_lt (t : Tip W) : slot t < (root t).1 := by simp [slot,root]

@[simp] theorem point_root (t : Tip W) : point (slot t) (root t) = t := by
  exact Prod.ext (Prod.ext rfl (by simp only [point,slot,root];omega)) rfl

theorem root_point {i : ℕ} {s : Site W} (h : i < s.1) : root (point i s) = s :=
  Prod.ext (by simp only [point,root];omega) rfl

namespace Data
def mean := ∫ z, (z.1:ℝ) ∂D.sites

class Positive : Prop where
  pos : 0 < D.mean

theorem positive [D.Positive] : 0 < D.mean := Positive.pos

def bonds : Measure (Bond W) := D.weights.prod Labels.unitLaw

instance : IsProbabilityMeasure D.bonds := by unfold bonds; infer_instance

def mass : Measure (Tip W) := Measure.sum fun i : ℕ =>
  (D.sites.restrict {s | i < s.1}).map (point i)

def palm : Measure (Tip W) := (ENNReal.ofReal D.mean)⁻¹ • D.mass

theorem raw (f : Tip W → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t, f t ∂D.mass) = ∫⁻ s, ∑ i ∈ range s.1, f (point i s) ∂D.sites := by
  let a (i : ℕ) : Set (Site W) := {s | i < s.1}
  have ha (i : ℕ) : MeasurableSet (a i) := measurableSet_lt measurable_const measurable_fst
  let g (i : ℕ) := (a i).indicator (f ∘ point i)
  have he (i : ℕ) : (∫⁻ t, f t ∂(D.sites.restrict (a i)).map (point i)) = ∫⁻ s, g i s ∂D.sites := by
    rw [lintegral_map hf (mpoint i), show g i = _ from rfl, lintegral_indicator (ha i)]
    rfl
  rw [mass,lintegral_sum_measure]
  change (∑' i, ∫⁻ t, f t ∂(D.sites.restrict (a i)).map (point i)) = _
  simp_rw [he]
  rw [← lintegral_tsum (fun i => ((hf.comp (mpoint i)).indicator (ha i)).aemeasurable)]
  exact lintegral_congr fun s => (tsum_eq_sum (s:=range s.1) (fun i hi =>
    Set.indicator_of_notMem (show s ∉ a i from mt mem_range.mpr hi) _)).trans
      (sum_congr rfl fun _ hi => Set.indicator_of_mem (mem_range.mp hi) _)

theorem mass_univ : D.mass Set.univ = ENNReal.ofReal D.mean := by
  have he := D.raw (fun _ => 1) measurable_const
  rw [mean,ofReal_integral_eq_lintegral_ofReal D.finite (Eventually.of_forall fun s =>
    Nat.cast_nonneg _)]
  simpa using he

variable [D.Positive]

instance : IsProbabilityMeasure D.palm := by
  constructor
  rw [palm,smul_apply,smul_eq_mul,D.mass_univ,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr D.positive).ne' ENNReal.ofReal_ne_top]

theorem size_bias (f : Tip W → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ s, ∑ i ∈ range s.1, f (point i s) ∂D.sites) =
      ENNReal.ofReal D.mean * ∫⁻ t, f t ∂D.palm := by
  rw [← D.raw f hf,palm,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr D.positive).ne' ENNReal.ofReal_ne_top,one_mul]

end Data
end
end Bethe.GW
