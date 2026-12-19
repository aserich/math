-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import StationaryLimit

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Stationary

open Fusion Cavity Bulk
attribute [local instance] carrierMeasurable carrierBorel

variable {p : ℕ} {d : ℝ≥0} {F : Table κ p} {z : ℝ}

lemma lower (hd : 0 < d) (hs : Bulk.Symmetric F) (hr : Reversible F)
    (hz : z ∈ values d F) : gameValue d F ≤ z := by
  obtain ⟨l,T,hl,hm,hb⟩ := hz
  have hv := (poisson_formula hd hs hr).1.comp hl
  have he (ε : ℝ) (hε : 0 < ε) : gameValue d F ≤ z + 2*(intensity p d:ℝ)*ε := by
    refine le_of_tendsto_of_tendsto hv (hm.add_const _) ?_
    filter_upwards [hb ε hε] with n hn
    exact lower_at hd hr _ hn
  have ht := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (2*(intensity p d:ℝ))).const_add z
  rw [mul_zero,add_zero] at ht
  exact ge_of_tendsto ht (Eventually.of_forall fun n => he _ (by positivity))

lemma attainment (hd : 0 < d) (hs : Bulk.Symmetric F) (hr : Reversible F) :
    gameValue d F ∈ values d F := by
  let δ : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have he : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha (n : ℕ) := ((eventually_ge_atTop n).and
    (near_mp d hs (show 0 < δ n by unfold δ; positivity))).exists
  choose l hl T hT using (show ∀ n : ℕ, ∃ l : ℕ, n ≤ l ∧
      ∃ T : Trial l, Balanced d F T (5*δ n) ∧ mp d F T ≤ energyFloor d F + 6*δ n from ha)
  have ht : Tendsto l atTop atTop := tendsto_atTop_mono hl tendsto_id
  refine ⟨l,T,ht,?_,?_⟩
  · have hc := value_limit hs hr hd
    rw [gameValue,hc.liminf_eq]
    have h₁ := (hc.comp ht).sub ((he.const_mul 5).const_mul (2*(intensity p d:ℝ)))
    have h₂ := (he.const_mul 6).const_add (energyFloor d F)
    rw [mul_zero,mul_zero,sub_zero] at h₁
    rw [mul_zero,add_zero] at h₂
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂
      (fun n => sub_le_iff_le_add.mpr (lower_at hd hr _ (hT n).1)) (fun n => (hT n).2)
  · intro ε hε
    have hu := he.const_mul 5
    rw [mul_zero] at hu
    filter_upwards [hu.eventually (gt_mem_nhds hε)] with n hn
    exact fun v => ((hT n).1 v).trans hn.le

theorem stationary_formula (hd : 0 < d) (hs : Bulk.Symmetric F) (hr : Reversible F) :
    IsLeast (values d F) (gameValue d F) :=
  ⟨attainment hd hs hr,fun _ => lower hd hs hr⟩

theorem signed_stationary (p : ℕ) (hd : 0 < d) (β : ℝ) :
    ∃ z, IsLeast (values d (signedTable p β)) z ∧
      Tendsto (OAI.DilutedSpinGlass.pressure (OddLower.model (p+1) d β))
        atTop (𝓝 (Real.log 2 + z)) :=
  ⟨_,stationary_formula hd (signed_symmetric p β) (signed_reversible p β),counting_formula p hd β⟩

#print axioms signed_stationary

end Stationary

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
