module
public import Bethe.TreeTheorem

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


variable (T : Tree)

/-- Truncate the half-tree on the v side of port i, at depth n-1.
Counting one per vertex gives its size, and counting the external
field instead gives the total field on that side. -/
def branch (f : T.V → ℝ≥0∞) : ℕ → T.V → ℕ → ℝ≥0∞
  | 0 => fun _ _ => 0
  | n+1 => fun v i => f v + ∑ j ∈ (T.ports v).erase i, T.flip (branch f n) v j

def half (f : T.V → ℝ≥0∞) (v : T.V) (i : ℕ) := ⨆ n, T.branch f n v i
def mass (f : T.V → ℝ≥0∞) (v : T.V) := f v + T.star (T.flip (T.half f)) v
def ballMass (f : T.V → ℝ≥0∞) (n : ℕ) (v : T.V) := f v + T.star (T.flip (T.branch f n)) v

theorem merase (i : ℕ) : Measurable fun v => (T.ports v).erase i :=
  meas_discrete (fun s : Finset ℕ => s.erase i) T.mp

theorem mbranch {f : T.V → ℝ≥0∞} (hf : Measurable f) (n i : ℕ) :
    Measurable fun v => T.branch f n v i := by
  induction n generalizing i with
  | zero => exact measurable_const
  | succ n ih =>
    exact hf.add (meas_sum (T.merase i) (T.mflip (f:=T.branch f n) ih))

theorem mhalf {f : T.V → ℝ≥0∞} (hf : Measurable f) (i : ℕ) :
    Measurable fun v => T.half f v i := Measurable.iSup fun n => T.mbranch hf n i

theorem mmass {f : T.V → ℝ≥0∞} (hf : Measurable f) : Measurable (T.mass f) :=
  hf.add (T.mstar (T.mflip (f:=T.half f) (T.mhalf hf)))

theorem mballMass {f : T.V → ℝ≥0∞} (hf : Measurable f) (n : ℕ) : Measurable (T.ballMass f n) :=
  hf.add (T.mstar (T.mflip (f:=T.branch f n) (T.mbranch hf n)))

theorem branch_mono (f : T.V → ℝ≥0∞) (v : T.V) (i : ℕ) :
    Monotone fun n => T.branch f n v i := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  induction n generalizing i v with
  | zero => exact bot_le
  | succ n ih =>
    rw [branch,branch]
    exact add_le_add le_rfl (sum_le_sum fun _ _ => ih _ _)

theorem branch_lim (f : T.V → ℝ≥0∞) (v : T.V) (i : ℕ) :
    Tendsto (fun n => T.branch f n v i) atTop (𝓝 (T.half f v i)) :=
  tendsto_atTop_iSup (T.branch_mono f v i)

theorem branch_eq (f : T.V → ℝ≥0∞) (v : T.V) (i : ℕ) :
    T.half f v i = f v + ∑ j ∈ (T.ports v).erase i, T.flip (T.half f) v j := by
  refine tendsto_nhds_unique ((T.branch_lim f v i).comp (tendsto_add_atTop_nat 1)) ?_
  exact Tendsto.const_add _ (tendsto_finsetSum _ (fun j _ => T.branch_lim f (T.move v j) (T.back v j)))

theorem ballMass_lim (f : T.V → ℝ≥0∞) (v : T.V) :
    Tendsto (fun n => T.ballMass f n v) atTop (𝓝 (T.mass f v)) :=
  Tendsto.const_add _ (tendsto_finsetSum _ (fun j _ => T.branch_lim f (T.move v j) (T.back v j)))

theorem split_mass (f : T.V → ℝ≥0∞) {v : T.V} {i : ℕ} (h : i ∈ T.ports v) :
    T.mass f v = T.half f v i + T.flip (T.half f) v i := by
  rw [T.branch_eq f v i,add_assoc,sum_erase_add _ _ h];rfl

theorem move_mass (f : T.V → ℝ≥0∞) {v : T.V} {i : ℕ} (h : i ∈ T.ports v) :
    T.mass f (T.move v i) = T.mass f v := by
  rw [T.split_mass f (T.incidence _ _ h),T.split_mass f h,add_comm]
  change T.flip (T.flip (T.half f)) v i + _ = _
  rw [T.flip_flip _ h];rfl

def side (v : T.V) (i : ℕ) := T.half (fun _ => 1) v i
def size := T.mass (fun _ => 1)
def fieldSum := T.mass (fun v => ENNReal.ofReal (T.b v))
def reciprocal (v : T.V) := (T.size v).toReal⁻¹
def correction (c : ℝ) (v : T.V) :=
  T.reciprocal v * log (1+c*exp (-(T.fieldSum v).toReal))

theorem msize : Measurable T.size := T.mmass measurable_const
theorem mside (i : ℕ) : Measurable (fun v => T.side v i) := T.mhalf measurable_const i
theorem mreciprocal : Measurable T.reciprocal := T.msize.ennreal_toReal.inv
theorem mcorrection (c : ℝ) : Measurable (T.correction c) := by
  have hh : Measurable T.fieldSum := T.mmass T.mb.ennreal_ofReal
  exact T.mreciprocal.mul (measurable_const.add
    (measurable_const.mul hh.ennreal_toReal.neg.exp)).log

theorem size_ge (v : T.V) : 1 ≤ T.size v := le_add_of_nonneg_right bot_le

theorem size_ge' {v : T.V} (h : T.size v ≠ ∞) : 1 ≤ (T.size v).toReal := by
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono h (T.size_ge v)

theorem reciprocal_unit (v : T.V) : UnitProb (T.reciprocal v) := by
  by_cases h : T.size v = ∞
  · simp [reciprocal,h,UnitProb]
  exact ⟨inv_nonneg.mpr ENNReal.toReal_nonneg,inv_le_one_of_one_le₀ (T.size_ge' h)⟩

theorem mreciprocal_int : Integrable T.reciprocal T.μ :=
  int_bound T.mreciprocal (L:=1) fun v =>
    (abs_of_nonneg (T.reciprocal_unit v).1).trans_le (T.reciprocal_unit v).2

end
end Bethe.Tree
