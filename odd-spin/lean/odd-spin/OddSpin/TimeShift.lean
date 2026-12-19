module
public import OddSpin.DenseStability

@[expose] public section
open MeasureTheory Set Filter Topology
namespace OddSpin.Clock
noncomputable section
open Replica

/-! # Moving time away from a measurable set
We use the Jacobian 1 + h(|E| − 1_E) with 0 < h < 1/2. It moves
no height by more than h|E|. This avoids approximating discontinuous
test functions by smooth ones and is useful even for atoms of a quantile.
-/

def mass (E : Set ℝ) := unit.real E
def seen (E : Set ℝ) (t : ℝ) := (unit.restrict E).real (Iic t)
def drift (E : Set ℝ) (t : ℝ) := mass E*seen univ t - seen E t
def shift (E : Set ℝ) (h t : ℝ) := t+h*drift E t

variable {x y h : ℝ} (E : Set ℝ)

lemma mass_nn : 0 ≤ mass E := measureReal_nonneg
lemma mass_le : mass E ≤ 1 := measureReal_le_one

lemma seen_range (t : ℝ) : seen E t ∈ Icc (0:ℝ) (mass E) := by
  refine ⟨measureReal_nonneg,?_⟩
  rw [seen,measureReal_restrict_apply measurableSet_Iic]
  exact measureReal_mono inter_subset_right

lemma drift_bound (t : ℝ) : |drift E t| ≤ mass E := by
  obtain ⟨ha,hb⟩ := seen_range E t
  obtain ⟨hc,hd⟩ := seen_range univ t
  have h' := hd.trans (mass_le _)
  have he := mass_nn E
  rw [drift,abs_le]
  constructor <;> nlinarith

lemma shift_bound (hh : 0 ≤ h) (t : ℝ) : |shift E h t-t| ≤ h*mass E := by
  rw [shift,add_sub_cancel_left,abs_mul,abs_of_nonneg hh]
  exact mul_le_mul_of_nonneg_left (drift_bound _ _) hh

lemma seen_diff (hle : x ≤ y) :
    seen E y-seen E x ∈ Icc (0:ℝ) (y-x) := by
  rw [seen,seen,← Iic_union_Ioc_eq_Iic hle,measureReal_union (by
    rw [Set.disjoint_left]; exact fun _ h₁ h₂ => (not_le.mpr h₂.1) h₁) measurableSet_Ioc,
    add_sub_cancel_left,measureReal_restrict_apply measurableSet_Ioc,unit]
  refine ⟨measureReal_nonneg,(measureReal_mono (s₂:=Ioc x y) inter_subset_left).trans ?_⟩
  rw [measureReal_restrict_apply measurableSet_Ioc]
  exact (measureReal_mono (s₂:=Ioc x y) inter_subset_left (by rw [Real.volume_Ioc]; finiteness)).trans
    (by rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hle)])

lemma shift_diff (hh : h ∈ Ioo (0:ℝ) (1/2)) (hle : x ≤ y) :
    shift E h y-shift E h x ∈ Icc ((y-x)/2) (2*(y-x)) := by
  obtain ⟨ha,hb⟩ := seen_diff E hle
  obtain ⟨hc,hd⟩ := seen_diff univ hle
  have he := mass_nn E
  have hf := mass_le E
  have h' : drift E y-drift E x ∈ Icc (x-y) (y-x) := by
    unfold drift
    constructor <;> nlinarith
  unfold shift
  constructor <;> nlinarith [h'.1,h'.2,hh.1,hh.2]

lemma shift_mono (hh : h ∈ Ioo (0:ℝ) (1/2)) : StrictMono (shift E h) := by
  intro x y hxy
  linarith [(shift_diff E hh hxy.le).1]

lemma shift_dist (hh : h ∈ Ioo (0:ℝ) (1/2)) (t s : ℝ) :
    dist (shift E h t) (shift E h s) ∈ Icc (dist t s/2) (2*dist t s) := by
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total s t with h'|h'
  · rw [abs_of_nonneg (sub_nonneg.mpr ((shift_mono E hh).monotone h')),
      abs_of_nonneg (sub_nonneg.mpr h')]
    exact shift_diff E hh h'
  rw [abs_sub_comm (shift E h t),abs_sub_comm t,abs_of_nonneg (sub_nonneg.mpr ((shift_mono E hh).monotone h')),
    abs_of_nonneg (sub_nonneg.mpr h')]
  exact shift_diff E hh h'

lemma shift_lip (hh : h ∈ Ioo (0:ℝ) (1/2)) : LipschitzWith 2 (shift E h) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using (shift_dist E hh x y).2

lemma seen_lo (hx : x ≤ 0) : seen E x = 0 := by
  have hv : unit (Iic x) = 0 := by
    rw [unit,Measure.restrict_apply measurableSet_Iic,
      show Iic x ∩ Ioc (0:ℝ) 1 = ∅ from Set.eq_empty_of_forall_notMem fun _ hb =>
        hb.2.1.not_ge (hb.1.trans hx)]
    simp
  rw [seen,measureReal_restrict_apply measurableSet_Iic]
  exact measureReal_mono_null (s₂:=Iic x) inter_subset_left (by rw [measureReal_def,hv]; rfl)

lemma seen_hi (hx : 1 ≤ x) : seen E x = mass E := by
  rw [seen,measureReal_restrict_apply measurableSet_Iic,mass]
  have he : Iic x =ᵐ[unit] (univ : Set ℝ) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))]
      with t ht
    exact iff_of_true (ht.2.trans hx) (mem_univ t)
  have hi : Iic x ∩ E =ᵐ[unit] E := by
    filter_upwards [he] with t ht
    simp [Set.mem_inter_iff,ht]
  exact congrArg ENNReal.toReal (measure_congr hi)

lemma seen_all : seen univ x = unit.real (Iic x) := by simp [seen]

lemma seen_mid (hx : x ∈ Icc (0:ℝ) 1) : seen univ x = x := by
  rw [seen_all,unit,measureReal_restrict_apply measurableSet_Iic,
    show Iic x ∩ Ioc (0:ℝ) 1 = Ioc 0 x from Set.ext fun _ => by
      simp only [mem_inter_iff,mem_Iic,mem_Ioc]
      exact ⟨fun ⟨hu,hv,_⟩ => ⟨hv,hu⟩,fun ⟨hu,hv⟩ => ⟨hv,hu,hv.trans hx.2⟩⟩,
    Real.volume_real_Ioc,sub_zero,max_eq_left hx.1]

lemma shift_lo (hx : x ≤ 0) : shift E h x = x := by simp [shift,drift,seen_lo _ hx]

lemma shift_hi (hx : 1 ≤ x) : shift E h x = x := by
  have hu : mass univ = 1 := probReal_univ
  simp [shift,drift,seen_hi _ hx,hu]

lemma onto (hh : h ∈ Ioo (0:ℝ) (1/2)) : Function.Surjective (shift E h) := by
  intro t
  rcases le_or_gt t 0 with ht|ht
  · exact ⟨t,shift_lo E ht⟩
  rcases le_or_gt 1 t with hu|hu
  · exact ⟨t,shift_hi E hu⟩
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (zero_le_one (α:=ℝ))
    (shift_lip E hh).continuous.continuousOn (show t ∈ Icc _ _ from
      ⟨by rw [shift_lo E le_rfl]; exact ht.le,by rw [shift_hi E le_rfl]; exact hu.le⟩)
  exact ⟨x,hx⟩

end
end OddSpin.Clock

