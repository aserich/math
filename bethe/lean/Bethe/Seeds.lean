module
public import Bethe.Tape
public import Bethe.DisjointClouds

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


namespace Labels
def unitLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure unitLaw := ⟨by
  rw [unitLaw,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,volume_Icc]
  simp⟩

instance : NullSingletonClass unitLaw := by unfold unitLaw; infer_instance

theorem unit_ae : ∀ᵐ x ∂unitLaw, UnitProb x := ae_restrict_mem measurableSet_Icc

theorem cdf {x : ℝ} (h : UnitProb x) : unitLaw.real (Set.Iic x) = x := by
  have he : Set.Iic x ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 x := by
    ext y
    exact ⟨fun e => ⟨e.2.1,e.1⟩,fun e => ⟨e.2,e.1,e.2.trans h.2⟩⟩
  rw [Measure.real,unitLaw,Measure.restrict_apply measurableSet_Iic,he,volume_Icc,
    sub_zero,ENNReal.toReal_ofReal h.1]

abbrev Pair := ℝ × ℝ
abbrev Ω := Cloud Pair
abbrev labelLaw := unitLaw.prod unitLaw
abbrev law := Address.iid labelLaw

theorem uniform (t : Address) {x : ℝ} (hx : UnitProb x) :
    law.real {z | (z t).2 ≤ x} = x := by
  have h : MeasurePreserving (fun z : Ω => (z t).2) law unitLaw :=
    measurePreserving_snd.comp (Address.eval labelLaw t)
  exact (h.measureReal_preimage (s:=Set.Iic x) measurableSet_Iic.nullMeasurableSet).trans (cdf hx)

end Labels

open Labels
def reward (w p : ℝ) := h p + p*log w - log (1+w)
def theta (c w : ℝ) : ℝ := w/(1+c+w)

theorem theta_lt {c w : ℝ} (hc : 0 < c) (hw : 0 ≤ w) : theta c w < 1 :=
  (div_lt_iff₀ (by positivity : 0 < 1+c+w)).mpr (by linarith)

theorem theta_unit {c w : ℝ} (hc : 0 < c) (hw : 0 ≤ w) : UnitProb (theta c w) :=
  ⟨div_nonneg hw (by positivity),(theta_lt hc hw).le⟩

theorem theta_le {c w W : ℝ} (hc : 0 < c) (hw : 0 ≤ w) (h : w ≤ W) :
    theta c w ≤ theta c W := by
  have hW := hw.trans h
  unfold theta;rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [h,mul_le_mul_of_nonneg_left h hc.le]

namespace Tree
variable (T : Tree)

abbrev seeds := T.tape labelLaw

def priority (x : T.V × Ω) (i : ℕ) := (T.read x i).1
def toss (x : T.V × Ω) (i : ℕ) := (T.read x i).2

theorem mpriority (i : ℕ) : Measurable fun x => T.priority x i := (T.mread i).fst
theorem mtoss (i : ℕ) : Measurable fun x => T.toss x i := (T.mread i).snd

structure Decision where
  p : T.V × Ω → ℕ → ℝ
  unit : ∀ x i, UnitProb (p x i)
  zero : ∀ x i, T.w x.1 i = 0 → p x i = 0
  meas : ∀ i, Measurable fun x => p x i
  symm : ∀ x, ∀ i ∈ T.ports x.1, p (T.hop x i) (T.back x.1 i) = p x i

variable {T} (F : T.Decision)

def Decision.kept (x : T.V × Ω) (i : ℕ) := T.toss x i ≤ F.p x i

theorem Decision.mkept (i : ℕ) : MeasurableSet {x | F.kept x i} :=
  measurableSet_le (T.mtoss i) (F.meas i)

theorem Decision.reverse (x : T.V × Ω) (i : ℕ) (h : i ∈ T.ports x.1) :
    F.kept x i ↔ F.kept (T.hop x i) (T.back x.1 i) := by
  rw [kept,kept,F.symm x i h,toss,toss,T.read_rev x h]

def Decision.opened : Tree := T.seeds.prune F.kept F.mkept F.reverse

theorem Decision.mem {x : T.V × Ω} {i : ℕ} :
    i ∈ F.opened.ports x ↔ i ∈ T.ports x.1 ∧ F.kept x i := mem_filter

theorem Decision.finite (hf : T.FiniteMean) : F.opened.FiniteMean :=
  (show Integrable (fun x => (T.seeds.degree x:ℝ)) T.seeds.μ from T.tape_finite labelLaw hf).mono'
    (meas_discrete (fun i : ℕ => (i:ℝ)) F.opened.mdegree).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (card_le_card (filter_subset _ _)))

def Decision.pay (x : T.V × Ω) (i : ℕ) := reward (T.w x.1 i) (F.p x i)

theorem Decision.mpay (i : ℕ) : Measurable fun x => F.pay x i := by
  have h₁ := F.meas i
  have h₂ : Measurable fun x : T.V × Ω => T.w x.1 i := (T.mw i).comp measurable_fst
  unfold pay reward h negMulLog; fun_prop

def Decision.gain (c : ℝ) (x : T.V × Ω) := T.b x.1 + F.opened.correction c x

def Decision.value (c : ℝ) :=
  (∫ x, F.gain c x ∂T.seeds.μ) + (∫ x, T.seeds.star F.pay x ∂T.seeds.μ)/2

/-- Only use real-valued scores when the loss term is integrable.
Every other score is minus infinity. -/
def Decision.finiteScore := Integrable (T.seeds.star F.pay) T.seeds.μ

variable (T) {c : ℝ} (hc : 0 < c)

def percolate (hc : 0 < c) : T.Decision where
  p x i := theta c (T.w x.1 i)
  unit x i := theta_unit hc (T.hw _ _)
  zero x i he := by simp [he,theta]
  meas i := by
    have hm : Measurable fun x : T.V × Ω => T.w x.1 i := (T.mw i).comp measurable_fst
    exact hm.div (measurable_const.add hm)
  symm x i hi := congrArg (theta c) (T.same x.1 i hi)

abbrev bonds (hc : 0 < c) := (T.percolate hc).opened

theorem kept_prob (v : T.V) (i : ℕ) :
    law.real {z | (T.percolate hc).kept (v,z) i} = theta c (T.w v i) :=
  uniform [T.letter v i] (theta_unit hc (T.hw _ _))

end Tree
end
end Bethe
