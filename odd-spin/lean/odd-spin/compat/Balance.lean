-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import OneMove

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


def debit (B : ℝ) (j : Fin N) (i : Cell N b) := if i.1=j then 2*B else 0

def Loose (S : State κ L N b p) (W : Finset (Cell N b)) (B : ℝ) : Prop :=
  (∀ i ∈ W, Vacant S i) ∧ ∀ z j a w,
    |S.H z w - S.H (Function.update z j a) w| + ∑ i ∈ W, debit B j i ≤ 2*B*b

lemma Loose.stable {S : State κ L N b p} {W : Finset (Cell N b)} {B : ℝ} (h : Loose S W B)
    (R : Rate p) (hb : 0 ≤ B) : Stable (S.frame R) (2*B*b) := by
  refine ⟨by positivity,fun z j a w => ?_⟩
  have hs : 0 ≤ ∑ i ∈ W, debit B j i :=
    Finset.sum_nonneg fun i _ => by unfold debit; split <;> positivity
  exact (le_add_of_nonneg_right hs).trans (h.2 z j a w)

omit [Fintype κ] [Nonempty κ] in
lemma paid {B : ℝ} (i : Cell N b) (z : Supply κ N b p) (j : Fin N)
    (a : Fin b → Draw κ N p) (f : Draw κ N p → ℝ) (hf : ∀ d, |f d| ≤ B) :
    |f (fetch z i) - f (fetch (Function.update z j a) i)| ≤ debit B j i := by
  by_cases hh : i.1=j
  · rw [debit,ite_eq_left hh]
    exact (abs_sub _ _).trans (by linarith [hf (fetch z i),hf (fetch (Function.update z j a) i)])
  · simp [fetch,debit,hh]

lemma keep {a b c d B C t : ℝ} (hx : |a-b| + (t+C) ≤ B) (hy : |c-d| ≤ t) :
    |a+c-(b+d)|+C ≤ B := by
  rw [show a+c-(b+d) = (a-b)+(c-d) by ring]
  linarith [abs_add_le (a-b) (c-d)]

omit [Fintype κ] [Nonempty κ] in
lemma Loose.attach {S : State κ L N b p} {W : Finset (Cell N b)} {B : ℝ}
    {i : Cell N b} (hi : i ∉ W) (h : Loose S (insert i W) B) (F : Table κ p)
    (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B) : Loose (attach S i F) W B := by
  constructor
  · intro j hj z d
    have hv := h.1 j (Finset.mem_insert_of_mem hj)
    have hn : i ≠ j := by rintro rfl; exact hi hj
    funext w
    change S.H (refill z j d) w + physicalCost S (fetch (refill z j d) i) F w =
      S.H z w + physicalCost S (fetch z i) F w
    rw [hv,fetch_other z hn]
  · intro z j a w
    have hh := h.2 z j a w
    rw [Finset.sum_insert hi] at hh
    exact keep hh (paid (B := B) i z j a (fun d => physicalCost S d F w)
      (by intro d; unfold physicalCost; split_ifs; exact hf _ _; simpa using hb))

omit [Fintype κ] [Nonempty κ] in
lemma Loose.receive {S : State κ L N b p} {W : Finset (Cell N b)} {B : ℝ}
    {i : Cell N b} (hi : i ∉ W) (h : Loose S (insert i W) B) (F : Table κ p) (v : control L p)
    (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B) : Loose (receive S i F v) W B := by
  constructor
  · intro j hj z d
    have hv := h.1 j (Finset.mem_insert_of_mem hj)
    have hn : i ≠ j := by rintro rfl; exact hi hj
    funext w
    dsimp only [Replacement.receive]
    rw [hv,fetch_other z hn]
  · intro z j a w
    have hh := h.2 z j a (pathFst _ w)
    rw [Finset.sum_insert hi] at hh
    exact keep hh (paid (B := B) i z j a
      (fun d => unaryCost S d F v (pathFst _ w) (pathSnd _ w))
      (by intro d; unfold unaryCost; split_ifs; exact pay_bound _ _ (hf _) _ _; simpa using hb))

lemma univ_debit (B : ℝ) (j : Fin N) :
    (∑ i : Cell N b, debit B j i) = 2*B*b := by
  rw [Fintype.sum_prod_type]
  simp [debit,mul_comm]

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
