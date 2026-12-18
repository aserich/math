module
public import Erasure.SecantLimit

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}
variable {ε u v z : ℝ}

theorem open_range (h : x ∈ Set.Ioo tie 1) :
    rate x ∈ Set.Ioo threshold 1 ∧ best (rate x) = x := by
  have hh : x ∈ Set.Icc (0.43:ℝ) 1 := ⟨tie_high.1.trans h.1.le,h.2.le⟩
  have hl : threshold < rate x := rate_up tie_high hh h.1
  have hu : rate x < 1 := (rate_up hh (by norm_num [Set.mem_Icc]) h.2).trans_eq
    (by norm_num [rate,response])
  have he : rate x ∈ Probability := ⟨by linarith [rate_bracket.1],hu.le⟩
  have ht := high_best he hl
  exact ⟨⟨hl,hu⟩,rate_up.injOn ht.1 hh ht.2.2⟩

theorem extrinsic_positive (he : ε ∈ Probability) (hl : threshold < ε) (hu : ε < 1) :
    Tendsto (marginal bits36 checks he) atTop (𝓝 (slope (best ε))) := by
  obtain ⟨hx,ht,hb⟩ := high_best he hl
  have hx' : best ε < 1 := lt_of_le_of_ne hx.2 (fun h => by
    rw [h,show rate 1 = 1 by norm_num [rate,response]] at hb
    exact hu.ne hb.symm)
  have hc : Continuous slope := by unfold slope response;fun_prop
  have hm : ∀ᶠ x in 𝓝 (best ε), x ∈ Set.Ioo tie 1 := Ioo_mem_nhds ht hx'
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb' => ?_⟩
  · have hh : ∀ᶠ x in 𝓝 (best ε), a < slope x := hc.continuousAt.eventually (Ioi_mem_nhds ha)
    obtain ⟨x,⟨h,h'⟩,hlt⟩ := (((hm.and hh).filter_mono
      (nhdsWithin_le_nhds (s := Set.Iio (best ε)))).and self_mem_nhdsWithin).exists
    obtain ⟨⟨hxl,hxu⟩,heq⟩ := open_range h
    have hhx : rate x < ε :=
      (rate_up ⟨tie_high.1.trans h.1.le,h.2.le⟩ hx hlt).trans_eq hb
    apply secant_left (show rate x ∈ Probability from
      ⟨by linarith [rate_bracket.1],hxu.le⟩) he hhx
    apply lt_of_lt_of_le _ (lower_slope _ _)
    rw [heq,mul_comm a]
    exact mul_lt_mul_of_pos_left h' (sub_pos.mpr hhx)
  have hh : ∀ᶠ x in 𝓝 (best ε), slope x < b := hc.continuousAt.eventually (Iio_mem_nhds hb')
  obtain ⟨x,⟨h,h'⟩,hlt⟩ := (((hm.and hh).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (best ε)))).and self_mem_nhdsWithin).exists
  obtain ⟨⟨hxl,hxu⟩,heq⟩ := open_range h
  have hhx : ε < rate x := hb ▸ rate_up hx ⟨tie_high.1.trans h.1.le,h.2.le⟩ hlt
  apply secant_right he (show rate x ∈ Probability from
    ⟨by linarith [rate_bracket.1],hxu.le⟩) hhx
  apply lt_of_le_of_lt (upper_slope _ _) _
  rw [heq,mul_comm b]
  exact mul_lt_mul_of_pos_left h' (sub_pos.mpr hhx)


end
end OnePool.Erasure
