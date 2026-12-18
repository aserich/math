module
public import Bethe.Configuration

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW
variable {C : Config} {W c : ℝ} {D : Data W} {P : Paint}

def fiber (d : ℕ) : Set (Site W) := {s | s.1 = d}
def freq (D : Data W) (d : ℕ) := D.sites.real (fiber d)

theorem fiber_meas (d : ℕ) : MeasurableSet (fiber (W:=W) d) :=
  measurableSet_eq_fun measurable_fst measurable_const

/-- All versions of the conditional field law are allowed,
including arbitrary choices at null degrees. -/
structure Fields (D : Data W) where
  kernel : ℕ → Measure (Mark W)
  [prob : ∀ d, IsProbabilityMeasure (kernel d)]
  joint : ∀ d S, MeasurableSet S →
    D.sites (Prod.snd ⁻¹' S ∩ fiber d) = D.sites (fiber d) * kernel d S

attribute [instance] Fields.prob

def canonical (D : Data W) : Fields D where
  kernel d := if D.sites (fiber d) = 0 then Measure.dirac ⟨0,le_rfl,D.cap⟩ else
    (D.sites (fiber d))⁻¹ • (D.sites.restrict (fiber d)).map Prod.snd
  prob d := by
    split
    · infer_instance
    next h =>
      constructor
      rw [smul_apply,smul_eq_mul,Measure.map_apply measurable_snd MeasurableSet.univ,
        Set.preimage_univ,Measure.restrict_apply_univ,ENNReal.inv_mul_cancel h (measure_ne_top _ _)]
  joint d S hS := by
    split
    next h =>
      rw [h,zero_mul]
      exact measure_mono_null Set.inter_subset_right h
    next h =>
      rw [smul_apply,smul_eq_mul,Measure.map_apply measurable_snd hS,
        Measure.restrict_apply (measurable_snd hS),← mul_assoc,ENNReal.mul_inv_cancel h
        (measure_ne_top _ _),one_mul]

def ink (P : Paint) (i : ℕ) : Set (Mark W) := {w | P.mark w.val = i}
theorem ink_meas (P : Paint) (i : ℕ) : MeasurableSet (ink (W:=W) P i) :=
  measurableSet_eq_fun (P.meas.comp measurable_subtype_coe) measurable_const

def siteCell (P : Paint) (d i : ℕ) : Set (Site W) :=
  Prod.snd ⁻¹' ink P i ∩ fiber d
def siteProb (K : Fields D) (P : Paint) (d i : ℕ) := (K.kernel d).real (ink P i)
def bondProb (D : Data W) (P : Paint) (j : ℕ) := D.weights.real (ink P j)

theorem siteCell_meas (P : Paint) (d i : ℕ) : MeasurableSet (siteCell (W:=W) P d i) :=
  (measurable_snd (ink_meas _ _)).inter (fiber_meas _)

theorem site_probability (K : Fields D) (P : Paint) (d i : ℕ) :
    D.sites.real (siteCell P d i) = freq D d * siteProb K P d i := by
  rw [measureReal_def,siteCell,K.joint d _ (ink_meas ..),ENNReal.toReal_mul]
  rfl

def tipCell (P : Paint) (d i j : ℕ) : Set (Tip W) :=
  root ⁻¹' siteCell P d i ∩ {t | slot t = j}

theorem tipCell_meas (P : Paint) (d i j : ℕ) : MeasurableSet (tipCell (W:=W) P d i j) :=
  (mroot (siteCell_meas P d i)).inter (measurableSet_eq_fun mslot measurable_const)

theorem tip_site {d i j : ℕ} (hj : j < d) (s : Site W) :
    ∑ k ∈ range s.1, (tipCell P d i j).indicator (1 : Tip W → ℝ≥0∞) (point k s) =
      (siteCell P d i).indicator (1 : Site W → ℝ≥0∞) s := by
  by_cases hs : s ∈ siteCell P d i
  · have hd : s.1 = d := hs.2
    have hu := hj.trans_eq hd.symm
    rw [Set.indicator_of_mem hs,sum_eq_single_of_mem j (mem_range.mpr hu)]
    · exact Set.indicator_of_mem (show point j s ∈ tipCell P d i j from
        ⟨show root (point j s) ∈ siteCell P d i by rw [root_point hu]; exact hs,rfl⟩) _
    intro k _ h
    exact Set.indicator_of_notMem (fun hz : point k s ∈ tipCell P d i j => h hz.2) _
  rw [Set.indicator_of_notMem hs]
  apply sum_eq_zero
  intro k hk
  apply Set.indicator_of_notMem
  intro he
  exact hs (root_point (mem_range.mp hk) ▸ (show root (point k s) ∈ siteCell P d i from he.1))

theorem tip_probability [D.Positive] (K : Fields D) (P : Paint) (d i j : ℕ) (hj : j < d) :
    D.palm.real (tipCell P d i j) = freq D d / D.mean * siteProb K P d i := by
  have he := D.size_bias _ (measurable_one.indicator (tipCell_meas P d i j))
  simp_rw [tip_site hj] at he
  rw [lintegral_indicator_one (siteCell_meas ..),lintegral_indicator_one (tipCell_meas ..)] at he
  have hu := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal D.positive.le,← measureReal_def,
    site_probability K] at hu
  rw [div_mul_eq_mul_div,eq_div_iff D.positive.ne',mul_comm]
  exact hu.symm

end
end Bethe.CM
