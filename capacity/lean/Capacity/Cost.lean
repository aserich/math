module

public import Capacity.Circuit

/-! Quantitative decoding bounds, including bit arithmetic. -/
@[expose] public section
namespace Capacity
open Filter Finset
noncomputable section

/-- Bounded by a polynomial in a specified scale. -/
def Poly (z f : ℕ → ℕ) := ∃ c d : ℕ, ∀ s,f s ≤ c*(z s)^d
namespace Poly
variable {z f g : ℕ → ℕ}

theorem const (z : ℕ → ℕ) (c : ℕ) : Poly z (fun _ ↦ c) :=
  ⟨c,0,fun _ ↦ by simp⟩
theorem lower (h : Poly z f) (hg : ∀ s,g s ≤ f s) : Poly z g := by
  obtain ⟨c,d,hd⟩ := h
  exact ⟨c,d,fun s ↦ (hg s).trans (hd s)⟩
theorem mul (h : Poly z f) (k : Poly z g) : Poly z (fun s ↦ f s*g s) := by
  obtain ⟨a,b,hb⟩ := h
  obtain ⟨c,d,hd⟩ := k
  exact ⟨a*c,b+d,fun s ↦ (Nat.mul_le_mul (hb s) (hd s)).trans_eq (by rw [pow_add];ring)⟩
theorem add (h : Poly z f) (k : Poly z g) (hz : ∀ s,0 < z s) :
    Poly z (fun s ↦ f s+g s) := by
  obtain ⟨a,b,hb⟩ := h
  obtain ⟨c,d,hd⟩ := k
  refine ⟨a+c,b+d,fun s ↦ ?_⟩
  rw [add_mul]
  exact Nat.add_le_add
    ((hb s).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hz s) (Nat.le_add_right _ _))))
    ((hd s).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hz s) (Nat.le_add_left _ _))))

theorem op (h : Poly z f) (hz : ∀ s,0 < z s) : Poly z (fun s ↦ Logic.op (f s)) :=
  (h.mul h).add (h.mul (h.add (h.mul h) hz)) hz

theorem compare (h : Poly z f) (k : Poly z g) (hz : ∀ s,0 < z s) :
    Poly z (fun s ↦ Logic.compareCost (f s) (g s)) :=
  ((((const z 2).mul h).mul (k.op hz)).add k hz).add (const z 1) hz

end Poly

theorem square_le_pow (t : ℕ) (ht : 4 ≤ t) : t*t ≤ 2^t := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ]
    nlinarith only [ih,Nat.mul_le_mul_right t ht,ht]

theorem dominates_poly (c d t : ℕ) (h : c+d+4 ≤ t) :
    c*(2^t)^d ≤ 2^(2^t) := by
  refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=c)).le).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans ?_ (square_le_pow t (by omega))
  nlinarith only [Nat.mul_le_mul_left t h,Nat.le_mul_of_pos_left c (by omega : 0 < t)]

theorem count_bits {ι : Type} [Fintype ι] (R : ι → ℝ) (n : ℕ) :
    Fintype.card (Index (MAC.lengths R n)) ≤ n*∑ i,⌈R i⌉₊ := by
  rw [Fintype.card_sigma,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [Fintype.card_fin]
  unfold MAC.lengths
  have he := mul_le_mul_of_nonneg_left (Nat.le_ceil (R i)) (Nat.cast_nonneg (α:=ℝ) n)
  rw [← Nat.cast_mul] at he
  exact (Nat.floor_mono he).trans_eq (Nat.floor_natCast _)

namespace MAC.Family
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} (A : Family X) (R : ι → ℝ)

def scale (s : ℕ) := 2^A.rounds s

omit [DecidableEq ι] in
theorem scale_pos (s : ℕ) : 0 < A.scale s := pow_pos (by decide) _

theorem leaves_poly : Poly A.scale A.leaves := by
  refine ⟨1,A.U.P.growth,fun s ↦ ?_⟩
  rw [leaves,scale,one_mul,← pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem digits_poly : Poly A.scale A.digits := by
  have hs : Poly A.scale (fun s ↦ 2^s) := by
    refine ⟨1,1,fun s ↦ ?_⟩
    rw [one_mul,pow_one]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left s A.plan.T)
  exact ((Poly.const A.scale A.U.P.factor).add
    ((Poly.const _ A.plan.overhead).mul hs) A.scale_pos).add (Poly.const _ 1) A.scale_pos

theorem width_poly : Poly A.scale A.width :=
  (A.digits_poly.mul A.leaves_poly).add (Poly.const _ 1) A.scale_pos

def localCost (Y : Type) [Fintype Y] (s : ℕ) :=
  (Fintype.card A.U.P.Visible*A.width s) *
    (Fintype.card (Fin A.U.B → Y)*(Fintype.card (Fin A.U.B)+1)) +
  (∑ i,⌈R i⌉₊) * Logic.compareCost (A.leaves s) (A.width s)

theorem local_poly (Y : Type) [Fintype Y] : Poly A.scale (A.localCost R Y) :=
  (((Poly.const _ _).mul A.width_poly).mul (Poly.const _ _)).add
    ((Poly.const _ _).mul (A.leaves_poly.compare A.width_poly A.scale_pos)) A.scale_pos

theorem cost_bound (s : ℕ) (Y : Type) [Fintype Y] :
    A.readCost R s Y ≤ A.uses s * A.localCost R Y s := by
  rw [readCost,localCost,mul_add (A.uses s)]
  apply Nat.add_le_add
  · rw [entryCount,← mul_assoc (A.uses s),← mul_assoc (A.uses s)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ A.U.hB)))
  rw [← mul_assoc (A.uses s)]
  exact Nat.mul_le_mul_right _ (count_bits R _)

theorem near (Y : Type) [Fintype Y] :
    ∃ c d : ℕ,∀ s,A.readCost R s Y ≤ A.uses s*(c*A.scale s^d) := by
  obtain ⟨c,d,hd⟩ := A.local_poly R Y
  exact ⟨c,d,fun s ↦ (A.cost_bound R s Y).trans (Nat.mul_le_mul_left _ (hd s))⟩

theorem quadratic (Y : Type) [Fintype Y] :
    ∀ᶠ s in atTop,A.readCost R s Y ≤ A.uses s^2 := by
  obtain ⟨c,d,h⟩ := A.near R Y
  filter_upwards [eventually_ge_atTop (c+d+4)] with s hs
  rw [sq]
  exact (h s).trans (Nat.mul_le_mul_left _ ((dominates_poly c d (A.rounds s)
    (hs.trans (Nat.le_add_left _ _))).trans (A.rounds_bound s)))

end MAC.Family
end
end Capacity

