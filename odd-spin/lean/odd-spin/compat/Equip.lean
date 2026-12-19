-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Balance

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]

variable {p b L N : ℕ}


def equip (S : State κ L N b p) (W : Finset (Cell N b)) (F : Table κ p) : State κ L N b p where
  Ω := S.Ω
  T := S.T
  V := S.V
  H z w := S.H z w + ∑ j ∈ W, physicalCost S (fetch z j) F w
  sees := S.sees

omit [Fintype κ] [Nonempty κ] in
lemma equip_empty (S : State κ L N b p) (F : Table κ p) : equip S ∅ F = S := by
  simp [equip]

omit [Fintype κ] [Nonempty κ] in
lemma equip_attach (S : State κ L N b p) {W : Finset (Cell N b)}
    {i : Cell N b} (hi : i ∉ W) (F : Table κ p) :
    attach (equip S W F) i F = equip S (insert i W) F := by
  unfold attach equip
  congr 1
  funext z w
  dsimp only [physicalCost]
  rw [Finset.sum_insert hi]
  ring

omit [Fintype κ] [Nonempty κ] in
lemma equip_receive (S : State κ L N b p) (W : Finset (Cell N b))
    (i : Cell N b) (F : Table κ p) (v : control L p) :
    receive (equip S W F) i F v = equip (receive S i F v) W F := by
  unfold receive equip
  congr 1
  funext z w
  dsimp only [physicalCost,unaryCost]
  ring

omit [Fintype κ] [Nonempty κ] in
lemma equip_vacant {S : State κ L N b p} {i : Cell N b} {W : Finset (Cell N b)}
    (hi : i ∉ W) (hv : Vacant S i) (F : Table κ p) :
    Vacant (equip S W F) i := by
  intro z d
  funext w
  dsimp only [equip]
  rw [hv]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [fetch_other z (show j ≠ i by rintro rfl; exact hi hj)]

lemma equip_stable {S : State κ L N b p} {W : Finset (Cell N b)} {B : ℝ}
    (h : Loose S W B) (R : Rate p) (F : Table κ p) (hb : 0 ≤ B)
    (hf : ∀ e s, |F e s| ≤ B) :
    Stable ((equip S W F).frame R) (2*B*b) := by
  refine ⟨by positivity,fun z j a w => ?_⟩
  let z' := Function.update z j a
  let G := fun (x : Supply κ N b p) (i : Cell N b) => physicalCost S (fetch x i) F w
  have hd : |(∑ i ∈ W, G z i) - (∑ i ∈ W, G z' i)| ≤ ∑ i ∈ W, debit B j i := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    exact paid (B := B) i z j a (fun d => physicalCost S d F w)
      (by intro d; unfold physicalCost; split_ifs; exact hf _ _; simpa using hb)
  change |S.H z w + (∑ i ∈ W, G z i) - (S.H z' w + (∑ i ∈ W, G z' i))| ≤ _
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add le_rfl hd).trans (h.2 z j a w))

lemma reservoir_stable {S : State κ L N b p} {W : Finset (Cell N b)} {B : ℝ}
    {i : Cell N b} (hi : i ∉ W) (h : Loose S (insert i W) B) (R : Rate p)
    (F : Table κ p) (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B) :
    Stable ((equip S W F).frame R) (2*B*b) := by
  apply equip_stable _ R F hb hf
  refine ⟨fun j hj => h.1 j (Finset.mem_insert_of_mem hj),?_⟩
  intro z j a w
  have ht := h.2 z j a w
  rw [Finset.sum_insert hi] at ht
  have hx : 0 ≤ debit B j i := by unfold debit; split <;> positivity
  exact (add_le_add le_rfl (le_add_of_nonneg_left hx)).trans ht

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
