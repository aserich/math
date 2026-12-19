-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ReservoirSelection

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Bulk

open Fusion Cavity
attribute [local instance] carrierMeasurable carrierBorel

variable {p : ℕ} {F : Table κ p} {d : ℝ≥0}

theorem lower_estimate (hs : Symmetric F) (hr : Reversible F) (hd : 0 < d)
    {A : ℝ} (hA : energyFloor d F < A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, upperValue d F L ≤ A+ε := by
  obtain ⟨B,hb,hf⟩ := finite_bound F
  obtain ⟨Ns,ht,hi⟩ := low_sizes d F hA
  exact cavity_criterion hr hd 0 (near_sequence d F Ns) ht
    (fun L n => context d F (Ns L n+1) (controls d F Ns L n))
    (fun _ _ => scatter_eq _ _ _ _) (exchange_sizes hb hf hs d _ ht)
    (increment_sizes hb hf hs d _ ht hi) ε he

theorem upper_estimate (F : Table κ p) (hd : 0 < d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, ∀ᶠ n in atTop, specific d F n ≤ upperValue d F L + ε := by
  filter_upwards [poisson_upper hd F he] with L hL
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hL] with n hn
  rw [← sub_le_iff_le_add]
  apply upper_standard
  intro q
  obtain ⟨M,hm⟩ := hn q
  exact ⟨M,sub_le_iff_le_add.mpr hm⟩

lemma upper_floor (F : Table κ p) (hd : 0 < d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, energyFloor d F ≤ upperValue d F L + ε := by
  filter_upwards [upper_estimate F hd he] with L hL
  apply liminf_le_of_le (specific_bounds d F).1
  intro b hb
  obtain ⟨n,h₁,h₂⟩ := (hb.and hL).exists
  exact h₁.trans h₂

theorem value_limit (hs : Symmetric F) (hr : Reversible F) (hd : 0 < d) :
    Tendsto (upperValue d F) atTop (𝓝 (energyFloor d F)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    filter_upwards [upper_floor F hd (half_pos (sub_pos.mpr ha))] with L hL
    linarith
  · intro b hb
    obtain ⟨a,ha,hab⟩ := exists_between hb
    filter_upwards [lower_estimate hs hr hd ha (half_pos (sub_pos.mpr hab))] with L hL
    linarith

theorem graph_limit (hs : Symmetric F) (hr : Reversible F) (hd : 0 < d) :
    Tendsto (fun n => poissonGraph d F n/n) atTop (𝓝 (energyFloor d F)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  change Tendsto (specific d F) _ _
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    exact eventually_lt_of_lt_liminf ha (specific_bounds d F).1
  · intro b hb
    obtain ⟨a,ha,hab⟩ := exists_between hb
    obtain ⟨L,hL,hg⟩ := (((value_limit hs hr hd).eventually (gt_mem_nhds ha)).and
      (upper_estimate F hd (sub_pos.mpr hab))).exists
    filter_upwards [hg] with n hn
    linarith

#print axioms graph_limit
#print axioms value_limit

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
