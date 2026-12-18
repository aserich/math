module
public import Bethe.Wave

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {N n r i j R s : ℕ} {v : T.V}
    {Z : T.Mask} {f : T.V → ℕ → ℝ} {g : T.V → ℝ}

def Mask.pulse (Z : T.Mask) (f : T.V → ℕ → ℝ) (R r : ℕ) (v : T.V) (i : ℕ) :=
  if Z.wave R r v i then f v i else 0

def Mask.power (Z : T.Mask) (f : T.V → ℕ → ℝ) (R r : ℕ) :=
  ∫ v, T.star (Z.pulse f R r) v ∂T.μ

namespace Propagation
variable (H : Propagation Z f g)
include H

theorem pulse_m (R r : ℕ) : T.Messages (Z.pulse f R r) :=
  fun i => Measurable.ite (Z.wave_m R r i) (H.meas i) measurable_const

theorem pulse_nn (R r : ℕ) (v : T.V) (i : ℕ) : 0 ≤ Z.pulse f R r v i := by
  unfold Mask.pulse
  split
  · exact (H.unit _ _).1
  exact le_rfl

theorem pulse_bound (R r : ℕ) (v : T.V) (i : ℕ) (_ : i ∈ T.ports v) :
    |Z.pulse f R r v i| ≤ 1 := by
  rw [abs_of_nonneg (H.pulse_nn _ _ _ _),Mask.pulse]
  split
  · exact (H.unit _ _).2
  exact zero_le_one

theorem pulse_int (hf : T.FiniteMean) (R r : ℕ) : Integrable (T.star (Z.pulse f R r)) T.μ :=
  T.star_int hf (H.pulse_m _ _) (H.pulse_bound _ _)

omit H in
theorem single (hr : r ≤ R) (hi : i ∈ T.ports v) (hw : Z.wave R r v i) :
    T.star (Z.pulse f R r) v = f v i := by
  rw [star,sum_eq_single_of_mem i hi,Mask.pulse,ite_eq_left hw]
  exact fun j hj hn => ite_eq_right (fun he => hn (Mask.unique hr hr hj he hw).2)

theorem power_le (hf : T.FiniteMean) (hr : r < R) :
    Z.power f R r ≤ Z.power f R (r+1) := by
  have hm := H.pulse_m R (r+1)
  have hb := H.pulse_bound R (r+1)
  rw [Mask.power,Mask.power,T.transport hf _ hm hb]
  refine integral_mono_ae (H.pulse_int hf R r)
    (T.star_int hf (T.mflip hm) (fun v i hi => hb _ _ (T.incidence _ _ hi))) ?_
  filter_upwards [H.spread] with v hv
  by_cases hw : ∃ i ∈ T.ports v, Z.wave R r v i
  · obtain ⟨i,hi,he⟩ := hw
    rw [single hr.le hi he]
    refine (hv i hi (fun _ hj => Mask.other_free hr.le he hj)).trans ?_
    have heq : ∑ j ∈ (T.ports v).erase i, T.flip f v j =
        ∑ j ∈ (T.ports v).erase i, T.flip (Z.pulse f R (r+1)) v j :=
      sum_congr rfl fun _ hj => (ite_eq_left (Mask.forward hr hi he hj)).symm
    rw [heq]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => H.pulse_nn _ _ _ _
  rw [star,sum_eq_zero (fun i hi => show Z.pulse f R r v i = 0 from
    ite_eq_right (fun he => hw ⟨i,hi,he⟩))]
  exact sum_nonneg fun _ _ => H.pulse_nn _ _ _ _

theorem cap_sum (R : ℕ) :
    ∀ᵐ v ∂T.μ, ∑ r ∈ range R, T.star (Z.pulse f R r) v ≤ g v := by
  filter_upwards [H.cap,H.nn] with v hv hn
  by_cases he : ∃ r ∈ range R, ∃ i ∈ T.ports v, Z.wave R r v i
  · obtain ⟨r,hr,i,hi,hw⟩ := he
    rw [sum_eq_single_of_mem r hr,single (mem_range.mp hr).le hi hw]
    · exact hv i hi
    intro s hs hne
    exact sum_eq_zero fun j hj => ite_eq_right (fun hh => hne
      (Mask.unique (mem_range.mp hs).le (mem_range.mp hr).le hj hh hw).1)
  exact (sum_eq_zero (fun r hr => show T.star (Z.pulse f R r) v = 0 from
    sum_eq_zero fun i hi => ite_eq_right (fun hw => he ⟨r,hr,i,hi,hw⟩))).trans_le hn

theorem budget (hf : T.FiniteMean) (R : ℕ) :
    R * Z.power f R 0 ≤ ∫ v, g v ∂T.μ := by
  have hh (r : ℕ) (hr : r ≤ R) : Z.power f R 0 ≤ Z.power f R r := by
    induction r with
    | zero => exact le_rfl
    | succ r ih => exact (ih (by omega)).trans (H.power_le hf hr)
  have ht := sum_le_sum (s:=range R) (fun r hr => hh r (mem_range.mp hr).le)
  rw [sum_const,card_range,nsmul_eq_mul] at ht
  simp only [Mask.power] at ht
  rw [← integral_finsetSum _ (fun r _ => H.pulse_int hf R r)] at ht
  exact ht.trans (integral_mono_ae (integrable_finsetSum _ (fun r _ => H.pulse_int hf R r))
    H.int (H.cap_sum R))

end Propagation
end
end Bethe.Tree
