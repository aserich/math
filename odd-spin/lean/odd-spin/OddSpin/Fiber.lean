module

public import OddSpin.MomentRules

@[expose] public section
open MeasureTheory Filter
namespace OddSpin.Moment
noncomputable section

/-!
# Orthogonal projection after a cut of the tree

Each retained cell is averaged with its actual tree probability.
Cells with an odd-sized block are discarded. In particular it is
unnecessary to suppose that every formal partition has positive mass.
-/

structure Fiber (S : Slot) where
  Index : Type
  [finite : Fintype Index]
  code : S.Ω → Index
  kept : Index → Bool
  meas : ∀ i, MeasurableSet {t | code t = i}

attribute [instance] Fiber.finite

namespace Fiber
variable {S : Slot} (F : Fiber S)

def cell (i : F.Index) := {t | F.code t = i}
lemma cell_meas (i : F.Index) : MeasurableSet (F.cell i) := F.meas i
def mass (i : F.Index) := S.law.real (F.cell i)
def avg (x : S.Ω → ℝ) (i : F.Index) := (∫ t in F.cell i, x t ∂S.law) / F.mass i
def val (x : S.Ω → ℝ) (i : F.Index) := if F.kept i then F.avg x i else 0
def project (x : S.Ω → ℝ) (t : S.Ω) := F.val x (F.code t)

def Coarse (x : S.Ω → ℝ) : Prop :=
  ∃ g : F.Index → ℝ, (∀ i, F.kept i = false → g i = 0) ∧
    x =ᵐ[S.law] fun t => g (F.code t)

lemma projected (x : S.Ω → ℝ) : F.Coarse (F.project x) :=
  ⟨F.val x,fun i hi => by simp [val,hi],EventuallyEq.rfl⟩

lemma expansion (g : F.Index → ℝ) (w : S.Ω → ℝ) :
    (fun t => g (F.code t) * w t) =
      fun t => ∑ i, (F.cell i).indicator (fun t => g i * w t) t := by
  classical
  ext t
  rw [Finset.sum_eq_single (F.code t)]
  · simp [cell]
  · intro i _ hi
    exact Set.indicator_of_notMem (show t ∉ F.cell i from Ne.symm hi) _
  · simp

lemma measurable (x : S.Ω → ℝ) : Measurable (F.project x) := by
  have h := F.expansion (F.val x) (fun _ => 1)
  simp only [mul_one] at h
  unfold project
  rw [h]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator (F.cell_meas i)

lemma avg_bound {x : S.Ω → ℝ} {r : ℝ} (hr : 0 ≤ r) (hx : ∀ t, |x t| ≤ r)
    (i : F.Index) : |F.avg x i| ≤ r := by
  have hb := norm_integral_le_of_norm_le_const (μ := S.law.restrict (F.cell i))
    (C := r) (f := x) (Eventually.of_forall fun t => (Real.norm_eq_abs _).trans_le (hx t))
  rw [Real.norm_eq_abs,Measure.real,Measure.restrict_apply_univ] at hb
  unfold avg mass
  rw [abs_div,abs_of_nonneg measureReal_nonneg]
  rcases measureReal_nonneg (μ := S.law) (s := F.cell i) |>.eq_or_lt with h|h
  · rw [← h,div_zero]; exact hr
  exact (div_le_iff₀ h).mpr hb

lemma project_bound {x : S.Ω → ℝ} (hx : ∀ t, |x t| ≤ 1) (t : S.Ω) :
    |F.project x t| ≤ 1 := by
  unfold project val
  split
  · exact F.avg_bound zero_le_one hx _
  · norm_num

lemma project_on {x : S.Ω → ℝ} {i : F.Index} (hi : F.kept i = true)
    {t : S.Ω} (ht : t ∈ F.cell i) : F.project x t = F.avg x i := by
  change F.code t = i at ht
  simp [project,ht,val,hi]

lemma integral_avg (x : S.Ω → ℝ) (i : F.Index) :
    F.mass i * F.avg x i = ∫ t in F.cell i, x t ∂S.law := by
  by_cases h : F.mass i = 0
  · have hh : S.law (F.cell i) = 0 := by
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
    simp [Measure.restrict_eq_zero.mpr hh, h]
  rw [avg,mul_div_cancel₀ _ h]

lemma centered {x : S.Ω → ℝ} (hx : Integrable x S.law) (hx' : ∀ t, |x t| ≤ 1)
    {i : F.Index} (hi : F.kept i = true) :
    (∫ t in F.cell i, x t - F.project x t ∂S.law) = 0 := by
  have hz : Integrable (F.project x) S.law :=
    Replica.bounded (F.measurable x) (F.project_bound hx')
  rw [integral_sub hx.integrableOn hz.integrableOn, setIntegral_congr_fun (f := F.project x)
    (g := fun _ => F.avg x i) (F.cell_meas i) (fun _ ht => F.project_on hi ht),
    setIntegral_const,smul_eq_mul]
  exact sub_eq_zero.mpr (F.integral_avg x i).symm

theorem normal {x z : S.Ω → ℝ} (hx : Integrable x S.law) (hx' : ∀ t, |x t| ≤ 1)
    (hz : F.Coarse z) : (∫ t, z t * (x t - F.project x t) ∂S.law) = 0 := by
  have hv : Integrable (F.project x) S.law :=
    Replica.bounded (F.measurable x) (F.project_bound hx')
  obtain ⟨g,hg,h⟩ := hz
  have he : (fun t => z t * (x t - F.project x t)) =ᵐ[S.law]
      fun t => g (F.code t) * (x t - F.project x t) := by
    filter_upwards [h] with t ht
    rw [ht]
  rw [integral_congr_ae he,F.expansion g (fun t => x t - F.project x t),
    integral_finsetSum _ (f := fun i => (F.cell i).indicator (fun t => g i*(x t-F.project x t)))
      (fun i _ => ((hx.sub hv).const_mul (g i)).indicator (F.cell_meas i))]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_indicator (F.cell_meas i),integral_const_mul]
  cases hi : F.kept i with
  | false => rw [hg i hi, zero_mul]
  | true => rw [F.centered hx hx' hi,mul_zero]

end Fiber
end
end OddSpin.Moment
