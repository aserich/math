module

public import OddSpin.Fiber

@[expose] public section
open MeasureTheory Filter Set
namespace OddSpin.Moment
noncomputable section

/-!
# Projection at a single level

The pair projection deletes the initial interval and averages the
upper plateau. The measure on the split time is Lebesgue measure.
-/

lemma Fiber.avg_close {S : Slot} (F : Fiber S) {i : F.Index} (hp : 0 < F.mass i)
    {x : S.Ω → ℝ} (hx : Integrable x S.law) {q δ : ℝ}
    (he : ∀ᵐ t ∂S.law.restrict (F.cell i), |x t - q| ≤ δ) :
    |F.avg x i - q| ≤ δ := by
  have hh := norm_integral_le_of_norm_le_const (f := fun t => x t - q)
    (μ := S.law.restrict (F.cell i)) (C := δ)
    (by filter_upwards [he] with t ht; exact (Real.norm_eq_abs _).trans_le ht)
  rw [Real.norm_eq_abs,integral_sub hx.integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,measureReal_restrict_apply_univ,← F.integral_avg] at hh
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,mul_sub,abs_of_pos hp,mul_comm _ δ]
  exact hh

variable {H : Space} {m q δ : ℝ} {x z : Box H}

def pairCut (m : ℝ) : Fiber (Slot.mk ℝ Replica.unit) where
  Index := Bool
  code := fun t : ℝ => decide (m < t)
  kept := id
  meas i := by
    change MeasurableSet {t : ℝ | decide (m < t) = i}
    cases i
    · simpa only [decide_eq_false_iff_not,not_lt] using (show MeasurableSet {t : ℝ | t ≤ m}
        from measurableSet_Iic)
    · simpa only [decide_eq_true_eq] using (show MeasurableSet {t : ℝ | m < t}
        from measurableSet_Ioi)

def pairCell (m : ℝ) : (pairCut m).Index := true

lemma restrict_pair (hm : 0 ≤ m) :
    Replica.unit.restrict ((pairCut m).cell (pairCell m)) =
      (volume.restrict (Ioc m 1) : Measure ℝ) := by
  change Replica.unit.restrict {t : ℝ | decide (m < t) = true} = _
  simp only [decide_eq_true_eq,Replica.unit]
  change (volume.restrict _).restrict (Ioi m) = _
  rw [Measure.restrict_restrict measurableSet_Ioi]
  congr 1
  ext t
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hm.trans_lt h.1,h.2⟩⟩

lemma mass_pair (hm : m ∈ Ioo (0:ℝ) 1) :
    0 < (pairCut m).mass (pairCell m) := by
  change 0 < Replica.unit.real ((pairCut m).cell (pairCell m))
  rw [← measureReal_restrict_apply_univ,restrict_pair hm.1.le,
    measureReal_restrict_apply_univ,Real.volume_real_Ioc]
  exact lt_max_of_lt_left (sub_pos.mpr hm.2)

abbrev Branches (H : Space) := (i : ℕ) → Fiber (H i)

def part (F : Branches H) (m : ℝ) : (i : ℕ) → Fiber (axis H i)
  | 0 => pairCut m
  | i+1 => F i

def proj (F : Branches H) (m : ℝ) (x : Box H) : Box H :=
  fun i => (part F m i).project (x i)

def OneLevel (F : Branches H) (m : ℝ) (z : Box H) :=
  ∀ i, (part F m i).Coarse (z i)

variable (F : Branches H)

lemma proj_level (m : ℝ) (x : Box H) : OneLevel F m (proj F m x) :=
  fun i => (part F m i).projected (x i)

lemma proj_cube (m : ℝ) (hx : Cube x) : Cube (proj F m x) where
  meas i := (part F m i).measurable _
  bd i := (part F m i).project_bound (hx.bd i)

lemma proj_normal (hx : Cube x) (hz : OneLevel F m z) :
    ∀ i, orthogonal z (x - proj F m x) i :=
  fun i => (part F m i).normal (hx.int i) (hx.bd i) (hz i)

lemma centered (hm : m ∈ Ioo (0:ℝ) 1) (hx : Cube x) :
    (∫ t in m..1, pair (x - proj F m x) t) = 0 := by
  have h := (pairCut m).centered (hx.int 0) (hx.bd 0)
    (show (pairCut m).kept (pairCell m) = true from rfl)
  change (∫ t in (pairCut m).cell (pairCell m), pair x t - pair (proj F m x) t ∂Replica.unit) = 0 at h
  rw [restrict_pair hm.1.le] at h
  rw [intervalIntegral.integral_of_le hm.2.le]
  exact h

def Near (x : Box H) (m q δ : ℝ) : Prop :=
  ∀ᵐ t ∂Replica.unit, |pair x t - Replica.plateau m q t| ≤ δ

theorem near_proj (hm : m ∈ Ioo (0:ℝ) 1) (hx : Cube x)
    (hd : 0 ≤ δ) (he : Near x m q δ) :
    Near (proj F m x) m q δ := by
  have ha := (pairCut m).avg_close (mass_pair hm) (hx.int 0) (q := q) (δ := δ) (by
    change ∀ᵐ t ∂Replica.unit.restrict ((pairCut m).cell (pairCell m)), |pair x t - q| ≤ δ
    rw [restrict_pair hm.1.le]
    have hb := ae_mono (Measure.restrict_mono
      (Ioc_subset_Ioc hm.1.le le_rfl) (le_rfl : (volume : Measure ℝ) ≤ volume)) he
    filter_upwards [hb, ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := m) (b := (1:ℝ)))] with t ht hs
    simpa only [pair,Replica.plateau,hs.1,ite_true] using ht)
  filter_upwards with t
  by_cases h : m < t
  · have hc : t ∈ (pairCut m).cell (pairCell m) := decide_eq_true h
    change |(pairCut m).project (pair x) t - Replica.plateau m q t| ≤ δ
    erw [(pairCut m).project_on (x := pair x) (i := pairCell m) rfl hc,
      Replica.plateau,ite_eq_left h]
    exact ha
  · change |(pairCut m).project (pair x) t - Replica.plateau m q t| ≤ δ
    have he' : (pairCut m).kept ((pairCut m).code t) = false := decide_eq_false h
    erw [Fiber.project,Fiber.val,he',Replica.plateau,ite_eq_right h]
    simpa using hd

end
end OddSpin.Moment
