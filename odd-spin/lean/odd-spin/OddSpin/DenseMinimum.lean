module
public import OddSpin.DenseCost

@[expose] public section
open MeasureTheory Set Filter Topology
namespace OddSpin.Heat
noncomputable section
open Replica

/-! # The dense minimum and its supporting function -/

variable {k : ℕ} (A : Reference k) {y : ℝ → ℝ}

namespace Reference

def star (t : ℝ) := plateau A.m A.q t
def defect (y : ℝ) := -wall k A.c A.m A.v y

theorem star_cdf : CDF A.star := plateau_profile _ ⟨A.hq.1.le,A.hq.2.le⟩

lemma star_cost (hk : 0 < k) :
    cost k A.c A.star = stepCost k A.c A.m A.q :=
  plateau_cost _ hk A.hc.le ⟨A.hq.1.le,A.hq.2.le⟩

lemma le_c : A.v ≤ A.c := by
  rw [← A.cut]; exact mul_le_of_le_one_right A.hc.le (pow_le_one₀ A.hq.1.le A.hq.2.le)

lemma star_ref (hk : 0 < k) (t : ℝ) (ht : 0 ≤ t) :
    law k A.c A.star t = reference A.m A.v t := by
  unfold star
  rw [plateau_law _ hk _ _ _ ht,A.cut]

lemma star_site (hk : 0 < k) :
    site A.c (law k A.c A.star) = site A.c (reference A.m A.v) :=
  site_congr A.hc.le (A.star_cdf.law _ _) (CDF.reference _ _)
    (fun t ht => A.star_ref hk t ht.1.le)

lemma star_dist (hk : 0 < k) (B : ℝ → ℝ) :
    dist₁ 0 A.c B (reference A.m A.v) = dist₁ 0 A.c B (law k A.c A.star) :=
  Replica.io_eq A.hc.le fun t ht => by rw [A.star_ref hk _ ht.1.le]

lemma defect_nonneg (hk : 0 < k) {u : ℝ} (h : u ∈ Icc (0:ℝ) 1) :
    0 ≤ A.defect u := by
  by_cases h' : u = 0
  · simp [h',defect,wall,total,zero_pow hk.ne']
  by_cases hq : u = A.q
  · simp [hq,defect,A.contact]
  exact neg_nonneg.mpr (A.strict u ⟨h.1.lt_of_ne (Ne.symm h'),h.2⟩ hq).le

lemma defect_pos {u : ℝ} (h : u ∈ Ioc (0:ℝ) 1) (hq : u ≠ A.q) :
    0 < A.defect u := neg_pos.mpr (A.strict _ h hq)

lemma defect_cont : Continuous A.defect := (wall_cont _ _ _ _).neg

lemma defect_int (h : Profile y) :
    Integrable (fun t => A.defect (y t)) unit := eval_int unit A.defect_cont h.meas h.range

lemma star_zero (hk : 0 < k) (t : ℝ) : A.defect (A.star t) = 0 := by
  simp only [star,plateau,defect]
  split
  · simp [A.contact]
  · simp [wall,total,zero_pow hk.ne']

lemma defect_mean (h : Profile y) :
    (∫ t, A.defect (y t) ∂unit) = penalty k A.c*(∫ t, y t^(k+1) ∂unit) -
      ∫ t, total A.m A.v (levels k A.c y t) ∂unit := by
  have ht : Integrable (fun t => total A.m A.v (levels k A.c y t)) unit :=
    eval_int unit (total_cont continuous_const continuous_const continuous_id) (h.lev _ _)
      (h.levels _ A.hc.le)
  rw [← integral_const_mul,← integral_sub (((h.powers _).mean).const_mul _) ht]
  simp only [defect,wall,penalty,levels,neg_sub]

theorem support_bound (hk : 0 < k) (h : Profile y) :
    (∫ t, A.defect (y t) ∂unit)/2 ≤ cost k A.c y - cost k A.c A.star := by
  have h' := A.star_cdf.toProfile
  have he : (∫ t, A.defect (A.star t) ∂unit) = 0 := by simp [A.star_zero hk]
  rw [A.defect_mean h'] at he
  have ht := tangent A.m A.hv.le A.le_c (h.law k A.c)
  have hr : pairing 0 A.c (gamma A.m A.v) (law k A.c y) (reference A.m A.v) =
      pairing 0 A.c (gamma A.m A.v) (law k A.c y) (law k A.c A.star) :=
    Replica.io_eq A.hc.le fun t ha => by rw [A.star_ref hk _ ha.1.le]
  rw [hr,law,law, cdf_pair unit A.hc.le (h.lev k _) (h'.lev k _)
    (h.levels k A.hc.le) (h'.levels k A.hc.le), ← A.star_site hk] at ht
  rw [A.defect_mean h,cost,cost]
  unfold law at ht ⊢
  linarith

theorem minimum (hk : 0 < k) (h : Profile y) :
    cost k A.c A.star ≤ cost k A.c y := by
  have he : 0 ≤ ∫ t, A.defect (y t) ∂unit :=
    integral_nonneg (fun t => A.defect_nonneg hk (h.range t))
  linarith [A.support_bound hk h]

theorem two_level (hk : 0 < k) (m : Coeff) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    stepCost k A.c A.m A.q ≤ stepCost k A.c m u := by
  rw [← A.star_cost hk,← plateau_cost m hk A.hc.le hu]
  exact A.minimum hk (plateau_profile m hu).toProfile

end Reference
end
end OddSpin.Heat

