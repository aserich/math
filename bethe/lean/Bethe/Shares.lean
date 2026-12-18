module
public import Bethe.Branch

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


variable (T : Tree)

def rays (v : T.V) := (T.ports v).filter (fun i => T.flip T.side v i = ∞)
def N (v : T.V) := (T.rays v).card
def surplus (v : T.V) := max ((T.N v:ℝ)-2) 0

theorem mrays : Measurable T.rays :=
  measurable_finset_iff.mpr fun i => by
    apply measurableSet_setOfPred.mp
    simp only [rays,mem_filter]
    exact (T.mport i).inter (measurableSet_eq_fun (T.mflip (f:=T.side) T.mside i) measurable_const)

theorem mN : Measurable T.N := meas_discrete Finset.card T.mrays
theorem msurplus : Measurable T.surplus :=
  (((meas_discrete (fun x : ℕ => (x:ℝ)) T.mN).sub measurable_const).max measurable_const)

theorem side_split {v : T.V} {i : ℕ} (h : i ∈ T.ports v) :
    T.size v = T.side v i + T.flip T.side v i := T.split_mass _ h

theorem infinite_iff (v : T.V) :
    T.size v = ∞ ↔ (T.rays v).Nonempty := by
  change 1 + ∑ i ∈ T.ports v, T.flip T.side v i = ∞ ↔ _
  rw [ENNReal.add_eq_top,or_iff_right ENNReal.one_ne_top,← not_ne_iff,ENNReal.sum_ne_top]
  simp [rays,Finset.Nonempty]

theorem other_ray {v : T.V} {i : ℕ} :
    T.side v i = ∞ ↔ ∃ j ∈ T.rays v, j ≠ i := by
  unfold side
  rw [T.branch_eq,ENNReal.add_eq_top,or_iff_right ENNReal.one_ne_top,← not_ne_iff,ENNReal.sum_ne_top]
  simp only [not_forall,not_not,mem_erase,rays,mem_filter]
  constructor
  · rintro ⟨j,⟨he,hj⟩,hh⟩;exact ⟨j,⟨hj,hh⟩,he⟩
  rintro ⟨j,⟨hj,hh⟩,he⟩;exact ⟨j,⟨he,hj⟩,hh⟩

/-- A side receives its relative size on a finite edge cut. A unique
infinite side receives one and two infinite sides split equally. -/
def share (v : T.V) (i : ℕ) : ℝ :=
  if T.size v = ∞ then
    if T.flip T.side v i = ∞ then (if T.side v i = ∞ then 1/2 else 1) else 0
  else (T.flip T.side v i).toReal / (T.size v).toReal

theorem mshare (i : ℕ) : Measurable (fun v => T.share v i) := by
  have hm := T.mflip (f:=T.side) T.mside i
  exact Measurable.ite (measurableSet_eq_fun T.msize measurable_const)
    (Measurable.ite (measurableSet_eq_fun hm measurable_const)
      (Measurable.ite (measurableSet_eq_fun (T.mside i) measurable_const)
        measurable_const measurable_const) measurable_const)
    (hm.ennreal_toReal.div T.msize.ennreal_toReal)

theorem share_nn (v : T.V) (i : ℕ) : 0 ≤ T.share v i := by unfold share;split_ifs <;> positivity

theorem share_pair (v : T.V) (i : ℕ) (h : i ∈ T.ports v) :
    T.share v i + T.flip T.share v i = 1 := by
  have he : T.size (T.move v i) = T.size v := T.move_mass _ h
  have hh : T.flip T.side (T.move v i) (T.back v i) = T.side v i := T.flip_flip T.side h
  rw [flip,share,share,he,hh]
  rw [show T.side (T.move v i) (T.back v i) = T.flip T.side v i from rfl]
  by_cases ht : T.size v = ∞
  · have hh' := ht
    rw [T.side_split h,ENNReal.add_eq_top] at hh'
    rcases hh' with e|e <;> simp only [ht,e,ite_true] <;> split_ifs <;> norm_num
  have hs : (T.side v i).toReal + (T.flip T.side v i).toReal = (T.size v).toReal := by
    have hg := ht
    rw [T.side_split h,ENNReal.add_eq_top,not_or] at hg
    rw [T.side_split h,ENNReal.toReal_add hg.1 hg.2]
  rw [ite_eq_right ht,ite_eq_right ht,← add_div,add_comm,hs,div_self (by linarith only [T.size_ge' ht])]

theorem share_bound (v : T.V) (i : ℕ) (hi : i ∈ T.ports v) : |T.share v i| ≤ 1 := by
  rw [abs_of_nonneg (T.share_nn v i),← T.share_pair v i hi]
  exact le_add_of_nonneg_right (T.share_nn _ _)

theorem finite_share {v : T.V} (h : T.size v ≠ ∞) :
    T.star T.share v = 1-T.reciprocal v := by
  have st : T.size v = 1 + ∑ i ∈ T.ports v, T.flip T.side v i := rfl
  have hh := h
  rw [st,Ne,ENNReal.add_eq_top,not_or] at hh
  have hh' := ENNReal.sum_ne_top.mp (show (∑ i ∈ T.ports v, T.flip T.side v i) ≠ ∞ from hh.2)
  have he : (T.size v).toReal = 1+∑ i ∈ T.ports v, (T.flip T.side v i).toReal := by
    rw [st,ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.sum_ne_top.mpr hh'),
      ENNReal.toReal_one,ENNReal.toReal_sum hh']
  simp only [star,share,ite_eq_right h,← Finset.sum_div,reciprocal]
  have h0 := T.size_ge' h
  field_simp [show 0 < (T.size v).toReal by linarith only [h0]]
  linarith only [he]
theorem unique_ray {v : T.V} {i : ℕ} (hi : i ∈ T.rays v) :
    T.side v i ≠ ∞ ↔ T.N v = 1 := by
  constructor
  · intro hn
    have hh : T.rays v = {i} := by
      ext j;rw [mem_singleton]
      exact ⟨fun hj => by_contra fun he => hn (T.other_ray.mpr ⟨_,hj,he⟩),
        fun h => h.symm ▸ hi⟩
    rw [N,hh,card_singleton]
  intro hn h
  obtain ⟨j,hj,hji⟩ := T.other_ray.mp h
  obtain ⟨a,ha⟩ := card_eq_one.mp hn
  rw [ha,mem_singleton] at hi hj
  exact hji (hj.trans hi.symm)

theorem infinite_share {v : T.V} (h : T.size v = ∞) :
    T.star T.share v = 1 + T.surplus v/2 := by
  have hn : 0 < T.N v := card_pos.mpr ((T.infinite_iff v).mp h)
  have he : T.star T.share v = ∑ _i ∈ T.rays v, (if T.N v = 1 then 1 else (1:ℝ)/2) := by
    unfold star rays;rw [sum_filter]
    refine sum_congr rfl fun i hi => ?_
    unfold share
    by_cases hr : T.flip T.side v i = ∞
    · have h' := T.unique_ray (v:=v) (i:=i) (mem_filter.mpr ⟨hi,hr⟩)
      simp only [h,hr,ite_true,← h']
      by_cases hg : T.side v i = ∞ <;> simp [hg]
    simp [h,hr]
  rw [he,sum_const,nsmul_eq_mul,surplus]
  change T.N v * (_:ℝ) = _
  by_cases h1 : T.N v = 1
  · rw [h1];norm_num
  have h2 : (2:ℝ) ≤ T.N v := by exact_mod_cast (show 2 ≤ T.N v by omega)
  rw [ite_eq_right h1,max_eq_left (sub_nonneg.mpr h2)];ring

theorem share_total (v : T.V) :
    T.reciprocal v = 1 - T.star T.share v + T.surplus v/2 := by
  by_cases h : T.size v = ∞
  · rw [T.infinite_share h,reciprocal,h,ENNReal.toReal_top,inv_zero];ring
  have hh : T.N v = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (mt (T.infinite_iff v).mpr h))
  rw [T.finite_share h,surplus,hh];norm_num

theorem surplus_bound (v : T.V) : T.surplus v ≤ T.degree v := by
  have h : T.N v ≤ T.degree v := card_le_card (filter_subset _ _)
  exact max_le ((sub_le_self _ (by norm_num : (0:ℝ) ≤ 2)).trans (Nat.cast_le.mpr h))
    (Nat.cast_nonneg _)

theorem surplus_int (hf : T.FiniteMean) : Integrable T.surplus T.μ :=
  hf.mono' T.msurplus.aestronglyMeasurable (Eventually.of_forall fun v => by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact T.surplus_bound v)

theorem share_integral (hf : T.FiniteMean) :
    (∫ v, T.star T.share v ∂T.μ) = (∫ v, (T.degree v:ℝ) ∂T.μ)/2 := by
  have he (v : T.V) : (T.degree v:ℝ) = T.star T.share v + T.star (T.flip T.share) v := by
    unfold star;rw [← sum_add_distrib]
    simp only [sum_congr rfl (T.share_pair v),sum_const,nsmul_eq_mul,mul_one,degree]
  have hi := T.star_int hf T.mshare T.share_bound
  have hj := T.star_int hf (T.mflip T.mshare) (fun v i h => T.share_bound _ _ (T.incidence v i h))
  rw [funext he,integral_add hi hj,← T.transport hf T.share T.mshare T.share_bound];ring

theorem mass_identity (hf : T.FiniteMean) :
    (∫ v, T.reciprocal v ∂T.μ) =
      1 - (∫ v, (T.degree v:ℝ) ∂T.μ)/2 + (∫ v, T.surplus v ∂T.μ)/2 := by
  have hi := T.star_int hf T.mshare T.share_bound
  have hs := T.surplus_int hf
  have hc : Integrable (fun v => 1 - T.star T.share v) T.μ := (integrable_const _).sub hi
  rw [funext T.share_total]
  dsimp only
  rw [integral_add hc (hs.div_const 2),
    integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,integral_div,
    T.share_integral hf]

end
end Bethe.Tree
