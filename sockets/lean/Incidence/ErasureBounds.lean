module
public import Incidence.ErasureFormula

@[expose] public section
open Sockets Selection OnePool Finset Filter Real Topology
noncomputable section
namespace Codes.BEC
open Codes.Density Codes.Density.Xor
variable {k d m : ℕ} {u : ℝ} {x : Fin k → ℝ}


variable (v : Fin k → Fin d) (w : Fin k → Fin m) {p : Fin d → ℝ} {y : Fin k → ℝ}

theorem success_anti (I : Finset (Fin k)) (hy : y ∈ Cube k) (hle : x ≤ y) :
    success I y ≤ success I x :=
  Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr (hy.2 i)) (fun i _ => sub_le_sub_left (hle i) _)

theorem response_le (hy : y ∈ Cube k) (hle : x ≤ y) :
    response w x ≤ response w y := fun _ => sub_le_sub_left (success_anti _ hy hle) _

theorem update_le (hp : p ∈ Cube d) (hx : x ∈ Cube k) (hy : y ∈ Cube k) (hle : x ≤ y) :
    update v w p x ≤ update v w p y := fun _ =>
  mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ => (response_mem w hx).1 j)
    (fun j _ => response_le w hy hle j)) (hp.1 _)

theorem sites_le (hp : p ∈ Cube d) (hx : x ∈ Cube k) (hy : y ∈ Cube k) (hle : x ≤ y) :
    ∑ a, site v w p x a ≤ ∑ a, site v w p y a := sum_le_sum fun _ _ =>
  mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ => (response_mem w hx).1 j)
    (fun j _ => response_le w hy hle j)) (hp.1 _)

theorem multiple0 : multiple ∅ x = 0 := by simp [multiple,success]

theorem multiple_insert {i : Fin k} {I : Finset (Fin k)} (hi : i ∉ I) :
    multiple (insert i I) x = (1-x i) * multiple I x + x i * (1 - success I x) := by
  rw [multiple,sum_insert hi,erase_insert hi]
  have h : ∑ j ∈ I, x j * success ((insert i I).erase j) x =
      (1-x i) * ∑ j ∈ I, x j * success (I.erase j) x := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hne : j ≠ i := ne_of_mem_of_not_mem hj hi
    rw [Finset.erase_insert_of_ne hne.symm,success,prod_insert (notMem_mono (erase_subset _ _) hi)]
    unfold success
    ring
  rw [h, multiple,success,prod_insert hi]
  unfold success
  ring

theorem multiple_le (I : Finset (Fin k)) (hx : x ∈ Cube k) (hy : y ∈ Cube k) (hle : x ≤ y) :
    multiple I x ≤ multiple I y := by
  induction I using Finset.induction_on with
  | empty => rw [multiple0,multiple0]
  | @insert i I hi ih =>
    rw [multiple_insert hi,multiple_insert hi]
    have hn : multiple I y ≤ 1 - success I y :=
      sub_le_self _ (sum_nonneg fun j _ => mul_nonneg (hy.1 j) (success_mem _ hy).1)
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hx.2 i))
    have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_left (success_anti I hy hle) 1) (hx.1 i)
    simp only [Pi.one_apply] at h1
    linarith [mul_nonneg (sub_nonneg.mpr (hle i)) (sub_nonneg.mpr hn)]

theorem trapped (hp : p ∈ Cube d) {l r : Fin k → ℝ} (hl : l ∈ Cube k) (hr : r ∈ Cube k)
    (hle : l ≤ r) (ha : l ≤ update v w p l) (hb : update v w p r ≤ r) :
    ∃ x ∈ Cube k, update v w p x = x ∧ x ∈ Set.Icc l r := by
  have : Fact (l ≤ r) := ⟨hle⟩
  have hc : ∀ x : Set.Icc l r, x.val ∈ Cube k :=
    fun x => ⟨hl.1.trans x.property.1,x.property.2.trans hr.2⟩
  let T : Set.Icc l r →o Set.Icc l r := {
    toFun x := ⟨update v w p x.val,ha.trans (update_le v w hp hl (hc x) x.property.1),
      (update_le v w hp (hc x) hr x.property.2).trans hb⟩
    monotone' := fun x y h => update_le v w hp (hc x) (hc y) h }
  exact ⟨_,hc T.lfp,congrArg Subtype.val T.map_lfp,T.lfp.property⟩
end Codes.BEC
