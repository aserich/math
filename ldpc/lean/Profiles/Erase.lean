module
public import Profiles.Sample

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}

namespace Quantity
variable [Fintype S] (q : Quantity) (p : Selection.Dist S)

theorem erase_many (G : Report S) (C : X → Report S)
    (h : ∀ i, Block (C i).rate b) (s : Finset X) :
    |q.pay p (G * ∏ i ∈ s, C i) - q.pay p G| ≤ 4*b*s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,mul_comm (C i),← mul_assoc,card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact (abs_sub_le _ (q.pay p (G * ∏ j ∈ s, C j)) _).trans
      ((add_le_add (q.add_one p _ _ (h i)) ih).trans_eq (add_comm _ _))

variable [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

theorem erase (G : Report S) (C : X → Report S)
    (h : ∀ i, Block (C i).rate b) (e : I ↪ X) :
    |q.pay p (G * ∏ i, C i) - q.pay p (G * ∏ i, C (e i))| ≤
      4*b*((Fintype.card X:ℝ) - Fintype.card I) := by
  classical
  let s := univ.map e
  have hc : s.card = Fintype.card I := by rw [show s = univ.map e from rfl,card_map,card_univ]
  rw [← prod_map,← prod_sdiff (f := C) (subset_univ s),mul_comm (∏ x ∈ univ \ s, C x),
    ← mul_assoc]
  have hr : ((univ \ s).card:ℝ) = Fintype.card X - (Fintype.card I:ℝ) := by
    rw [card_sdiff_of_subset (subset_univ s),card_univ,Nat.cast_sub (card_le_univ s),hc]
  rw [← hr]
  exact q.erase_many _ _ _ h _

theorem retain (C : X → Report S) (D : Y → Report S)
    (h : ∀ i, Block (C i).rate b) (g : ∀ j, Block (D j).rate b) (e : I ↪ X) (f : J ↪ Y) :
    |q.pay p ((∏ i, C i) * ∏ j, D j) - q.pay p ((∏ i, C (e i)) * ∏ j, D (f j))| ≤
      4*b*((Fintype.card X:ℝ) - Fintype.card I + (Fintype.card Y - (Fintype.card J:ℝ))) := by
  rw [mul_add,mul_comm (∏ i, C i),mul_comm (∏ i, C (e i))]
  refine (abs_sub_le _ (q.pay p ((∏ j, D j) * ∏ i, C (e i))) _).trans
    (add_le_add (q.erase p _ C h e) ?_)
  rw [mul_comm (∏ j, D j),mul_comm (∏ j, D (f j))]
  exact q.erase p _ D g f

end Quantity

theorem abs_average [Fintype X] {p : Selection.Dist X} {f : X → ℝ}
    (h : ∀ i, p i ≠ 0 → |f i| ≤ c) : |p.E f| ≤ c := by
  refine (abs_sum_le_sum_abs (fun i => p i * f i) univ).trans
    ((sum_le_sum (g := fun i => p i * c) ?_).trans_eq (p.const c))
  intro i _
  rw [abs_mul,abs_of_nonneg (p.nn _)]
  by_cases hi : p i = 0
  · simp [hi]
  exact mul_le_mul_of_nonneg_left (h i hi) (p.nn _)

end
end Profiles

