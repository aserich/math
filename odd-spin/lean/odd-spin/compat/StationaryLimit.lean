-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import StationaryClass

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

variable {p L K N : ℕ} {d : ℝ≥0} {F : Table κ p} {ε B : ℝ}

def candidate (R : Population L N) : Trial L where
  α := R.α × Site N
  law := R.law
  mark a := code (R.src a)
  small _ := finite_code _ _ _

lemma mp_fit {X : Experiment L N} {R : Population L N} (hc : Scope X R p K B ε)
    (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B) (he : 0 ≤ ε)
    (ht : excess (intensity p d) B K ≤ ε) (hu : excess (excessRate p d) B K ≤ ε)
    (hx : Exchange d F 0 X ε) :
    Balanced d F (candidate R) (5*ε) ∧
    mp d F (candidate R) ≤ addSpin d F 0 X - addEdges d F X + 4*ε := by
  refine ⟨field_control 0 hc hb hf he ht hx,?_⟩
  have h₁ := fit_tests hc hb he ht (Q := Cavity.plain F L 0) (fun k => card_raw k p)
    (fun _ => raw_fits hb hf 0)
  have h₂ := fit_tests hc hb he hu (Q := batch F L) (fun k => card_bonds k p)
    (fun _ e _ => extra_fits hb hf e)
  simp_rw [ideal_plain,proxy_site] at h₁
  rw [model_batch] at h₂
  change siteVal d F (reference R.law 0 R.src) - p*(d:ℝ)*edge F (mixing R.law R.src) ≤ _
  unfold addSpin addEdges
  linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2]

theorem near_mp (d : ℝ≥0) (hs : Bulk.Symmetric F) (he : 0 < ε) :
    ∀ᶠ L in atTop, ∃ T : Trial L, Balanced d F T (5*ε) ∧ mp d F T ≤ energyFloor d F + 6*ε := by
  obtain ⟨B,hb,hf⟩ := finite_bound F
  obtain ⟨Ns,ht,hi⟩ := low_sizes d F (lt_add_of_pos_right (energyFloor d F) he)
  let X := fun L n => context d F (Ns L n+1) (controls d F Ns L n)
  obtain ⟨K,hK,hu⟩ := (((excess_limit (intensity p d) hb).eventually (gt_mem_nhds he)).and
    ((excess_limit (excessRate p d) hb).eventually (gt_mem_nhds he))).exists
  have ha := physical_approximation (near_sequence d F Ns) ht X (fun _ _ => scatter_eq _ _ _ _)
    (K*(p+1)+1) (show 0 ≤ B+B*K by positivity) he
  filter_upwards [ha] with L hL
  have hx := exchange_sizes hb hf hs d 0 ht L ε he
  have hg := increment_sizes hb hf hs d 0 ht hi L ε he
  obtain ⟨n,⟨⟨R,hR⟩,hex⟩,hinc⟩ := ((hL.and hx).and hg).exists
  obtain ⟨h₁,h₂⟩ := mp_fit hR hb hf he.le hK.le hu.le hex
  exact ⟨candidate R,h₁,h₂.trans ((add_le_add hinc le_rfl).trans_eq (by ring))⟩

end Stationary

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
