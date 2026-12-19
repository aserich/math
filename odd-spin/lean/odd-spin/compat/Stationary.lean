-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import FirstVariation

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Fusion

open PartOneProof.Kernel

open Batch Counts

variable {p L : ℕ}

lemma signed_join (β : ℝ) (e s : Spin) (j : Fin (p+1)) (v : Fin p → Spin) :
    signedTable p β e (join j s v) =
      (if e then β else -β)*(spin s*∏ i, spin (v i)) := by
  change _ * (∏ i, spin (join j s v i)) = _
  rw [Fin.prod_univ_succAbove _ j,join_head]
  simp only [join_tail]

theorem signed_reversible (p : ℕ) (β : ℝ) : Reversible (signedTable p β) := by
  refine ⟨fun _ => ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩,?_⟩
  intro L v e s y
  unfold pay lastCost
  congr 1
  funext t
  rw [signed_join,signed_join]
  cases e <;> cases s <;> simp [spin]

def first (d : ℝ≥0) (F : Table κ p) (V : Menu L p) (v : control L p) :=
  response (intensity p d) V.law V.v (fairStar F) v

lemma intensity_pos (p : ℕ) {d : ℝ≥0} (hd : 0 < d) : 0 < intensity p d := by
  unfold intensity; positivity

theorem peak {F : Table κ p} (hr : Reversible F) {d : ℝ≥0} (hd : 0 < d)
    (q : Hierarchy (L+1)) (V : Menu L p) {ε : ℝ}
    (hc : ∀ a, |first d F V a - field F q a| ≤ ε) :
    upperValue d F L ≤ game d F q V + 2*(intensity p d:ℝ)*ε := by
  obtain ⟨B,hb,hf⟩ := finite_bound F
  let _ : Nonempty (Menu L p) := ⟨V⟩
  apply (upperValue_le d F q).trans
  apply ciSup_le
  intro W
  have ht := supported_plane V.law V.v W.law W.v (star_regular L F hb hf)
    (fairGram hr L) (intensity_pos p hd) (field F q) hc
  unfold game siteVal fieldVal
  unfold site at ht
  linarith

theorem stationary_upper {F : Table κ p} (hr : Reversible F) {d : ℝ≥0} (hd : 0 < d)
    (q : Hierarchy (L+1)) (V : Menu L p) {ε : ℝ}
    (hc : ∀ a, |first d F V a - field F q a| ≤ ε)
    (he : fieldVal F q V = edge F q) :
    upperValue d F L ≤ siteVal d F V - p*(d:ℝ)*edge F q + 2*(intensity p d:ℝ)*ε := by
  refine (peak hr hd q V hc).trans (le_of_eq ?_)
  rw [game,he,intensity,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
  ring

#print axioms stationary_upper

end Fusion

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
