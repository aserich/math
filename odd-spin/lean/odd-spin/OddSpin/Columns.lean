module

public import OddSpin.Bundle

@[expose] public section

namespace OddSpin.Boolean
open Kernel
noncomputable section


/-!
Multiaffine extension of an arbitrary positive Boolean table,
including deterministic (boundary) input bits.
-/

variable {p : ℕ}

abbrev Pattern (p : ℕ) := Fin p → Bool
abbrev Inputs (p : ℕ) := Fin p → BitMean
abbrev Table (p : ℕ) := Pattern p → ℝ

def prob (z : BitMean) (b : Bool) := if b then (1+z.val)/2 else (1-z.val)/2

theorem prob_nonneg (z : BitMean) (b : Bool) : 0 ≤ prob z b := by
  obtain ⟨hl,hu⟩ := abs_le.mp z.property
  unfold prob
  split <;> linarith

def favored (z : BitMean) := decide (0 ≤ z.val)

theorem prob_favored (z : BitMean) : 0 < prob z (favored z) := by
  simp only [prob,favored,decide_eq_true_eq]
  split <;> linarith

def extend (W : Table p) (x : Inputs p) : ℝ :=
  ∑ t : Pattern p, W t * ∏ i, prob (x i) (t i)

theorem extend_pos {W : Table p} (hw : ∀ t, 0 < W t) (x : Inputs p) : 0 < extend W x := by
  apply Finset.sum_pos'
  · exact fun t _ => mul_nonneg (hw t).le (Finset.prod_nonneg (fun _ _ => prob_nonneg _ _))
  · exact ⟨fun i => favored (x i),Finset.mem_univ _,mul_pos (hw _)
      (Finset.prod_pos (fun i _ => prob_favored (x i)))⟩

def slice (W : Table p) (i : Fin p) (x : Inputs p) (b : Bool) : ℝ :=
  ∑ t : Pattern p, if t i = b then W t * ∏ l ∈ Finset.univ.erase i, prob (x l) (t l) else 0

lemma slice_pos {W : Table p} (hw : ∀ t, 0 < W t) (i : Fin p) (x : Inputs p) (b : Bool) :
    0 < slice W i x b := by
  apply Finset.sum_pos'
  · intro t _
    split
    · exact mul_nonneg (hw t).le (Finset.prod_nonneg (fun _ _ => prob_nonneg _ _))
    · exact le_rfl
  · let t := Function.update (fun j => favored (x j)) i b
    refine ⟨t,Finset.mem_univ t,?_⟩
    rw [ite_eq_left (show t i = b from Function.update_self ..)]
    refine mul_pos (hw t) (Finset.prod_pos fun l hl => ?_)
    dsimp only [t]
    rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
    exact prob_favored _

def other (W : Table p) (hw : ∀ t, 0 < W t) (i : Fin p) (x : Inputs p) : Weight :=
  ⟨slice W i x true,slice W i x false,slice_pos hw i x _,slice_pos hw i x _⟩

lemma product_slot (x : Inputs p) (i : Fin p) (z : BitMean) (t : Pattern p) :
    (∏ j, prob (Function.update x i z j) (t j)) =
      prob z (t i) * ∏ j ∈ Finset.univ.erase i, prob (x j) (t j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),Function.update_self]
  apply congrArg (fun u => prob z (t i) * u)
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem split_slot (W : Table p) (hw : ∀ t, 0 < W t) (i : Fin p) (x : Inputs p) (z : BitMean) :
    extend W (Function.update x i z) = column (other W hw i x) z.val := by
  dsimp only [extend, column, other, slice]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  rw [product_slot]
  cases t i <;> simp only [prob,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true]
    <;> ring

def reflect (flip : Bool) (z : BitMean) : BitMean :=
  ⟨signed flip z.val, by cases flip <;> simpa [signed] using z.property⟩

def write (i : Fin p) (x : Inputs p) (b : Bool × BitMean) :=
  Function.update x i (reflect b.1 b.2)

lemma writes_commute {i j : Fin p} (h : i ≠ j) (x : Inputs p) (a b : Bool × BitMean) :
    write j (write i x a) b = write i (write j x b) a :=
  Function.update_comm h _ _ x

end
end OddSpin.Boolean
