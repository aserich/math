module
public import Occupy.Color

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {I : Type} [Fintype I]

def pair (x y : I → Bool) : I → Bool × Bool := fun i => (x i,y i)
def off (x y : I → Bool) := pop (pair x y) (true,false)

theorem pop_add (x : I → Bool) :
    pop x true + pop x false = Fintype.card I := by
  simpa [pop] using card_filter_add_card_filter_not (s:=univ) (fun i => x i = true)

theorem pop_false {x : I → Bool} (h : pop x true = a) (hn : Fintype.card I = a+b) :
    pop x false = b := by have := pop_add x; omega

theorem pop_pair_row (x y : I → Bool) (c : Bool) :
    pop (pair x y) (c,true) + pop (pair x y) (c,false) = pop x c := by
  simp only [pop_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases h : y i <;> simp [pair,h]

theorem pop_pair_col (x y : I → Bool) (c : Bool) :
    pop (pair x y) (true,c) + pop (pair x y) (false,c) = pop y c := by
  simp only [pop_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases h : x i <;> simp [pair,h]

theorem off_symm {x y : I → Bool} (h : pop x true = pop y true) :
    pop (pair x y) (false,true) = off x y := by
  have := pop_pair_col x y true
  have := pop_pair_row x y true
  unfold off
  omega

theorem pair_pop {x y : I → Bool} (hn : Fintype.card I = a+b)
    (hx : pop x true = a) (hy : pop y true = a) (hj : off x y = j) (c : Bool × Bool) :
    pop (pair x y) c = if c.1 = c.2 then (if c.1 then a else b) - j else j := by
  have he := (off_symm (hx.trans hy.symm)).trans hj
  have hu := pop_pair_row x y true
  have hv := pop_pair_row x y false
  have hw := pop_false hx hn
  unfold off at hj
  rcases c with ⟨_|_,_|_⟩ <;> simp <;> omega

theorem off_le {x y : I → Bool} (hn : Fintype.card I = a+b)
    (hx : pop x true = a) (hy : pop y true = a) :
    off x y ≤ a ∧ off x y ≤ b := by
  have he := off_symm (hx.trans hy.symm)
  have hu := pop_pair_row x y true
  have hv := pop_pair_row x y false
  have hw := pop_false hx hn
  unfold off at *
  omega

variable [DecidableEq I]

def bits (I : Type) [Fintype I] [DecidableEq I] (a : ℕ) :=
  univ.filter (fun x : I → Bool => pop x true = a)
@[simp] theorem in_bits {x : I → Bool} : x ∈ bits I a ↔ pop x true = a := by
  simp [bits]

theorem bits_card (I : Type) [Fintype I] [DecidableEq I] (a : ℕ) :
    (bits I a).card = (Fintype.card I).choose a := by
  rw [← card_univ,← card_powersetCard]
  refine card_bij (fun x _ => univ.filter fun i => x i = true) ?_ ?_ ?_
  · intro x hx
    exact mem_powersetCard.mpr ⟨filter_subset _ _, in_bits.mp hx⟩
  · intro x _ y _ h
    funext i
    exact Bool.eq_iff_iff.mpr (by simpa using (Finset.ext_iff.mp h i))
  · intro S h
    let x := fun i => decide (i ∈ S)
    have he : univ.filter (fun i => x i = true) = S := by ext; simp [x]
    exact ⟨x, in_bits.mpr (by rw [pop,he]; exact (mem_powersetCard.mp h).2),he⟩
end
end Occupy
