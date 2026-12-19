module

public import Capacity.Ripple
public import Capacity.Unroll

/-! Exact bit costs of evaluating and comparing the likelihood pairs. -/
@[expose] public section
namespace Capacity
noncomputable section

namespace Logic

def op (b : ℕ) := b*b + b*(b+b*b)
def compareCost (n b : ℕ) := 2*n*op b + b+1

variable {U : Type} {S : Wires U} {src : Set (U → ℕ)} {f g : U → ℕ} {a b n : ℕ}

theorem fits (h : Formula src n f) (ha : 0 < a) (hb : a*n < b)
    (hu : ∀ x ∈ src,∀ u,x u ≤ 2^a) (u : U) : f u < 2^b := by
  have he : 2 ≤ 2^a := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hx := h.bound he hu u
  rw [← pow_mul] at hx
  exact hx.trans_lt (Nat.pow_lt_pow_right (by decide) hb)

theorem process (h : Formula src n f) (ha : 0 < a) (hb : a*n < b)
    (hu : ∀ x ∈ src,∀ u,x u ≤ 2^a) (hw : ∀ x ∈ src,Ready S b x) :
    Gates S ((n-1)*op b) (word b f) := by
  induction h with
  | const x _ => simpa using (ready_const (S:=S) (b:=b) x).copy
  | input hh => simpa using (hw _ hh).copy
  | @add m n x y hx hy ihx ihy =>
    have h1 := ihx (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) hb)
    have h2 := ihy (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) hb)
    let T := S ∪ (word b x ∪ word b y)
    have h3 : Ready T b x := ready_word fun _ hh ↦ Or.inr (Or.inl hh)
    have h4 : Ready T b y := ready_word fun _ hh ↦ Or.inr (Or.inr hh)
    refine (((h1.both h2).seq ((adder h3 h4).more
      (Nat.le_add_right _ _ : b*b ≤ op b)))).more ?_
    have he : m+n-1 = (m-1)+(n-1)+1 := by have := hx.pos;have := hy.pos;omega
    rw [he,add_mul,add_mul,one_mul]
    exact le_rfl
  | @mul m n x y hx hy ihx ihy =>
    have hm := lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_add_right m n)) hb
    have hn := lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_add_left n m)) hb
    let T := S ∪ (word b x ∪ word b y)
    have h3 : Ready T b x := ready_word fun _ hh ↦ Or.inr (Or.inl hh)
    have h4 : Ready T b y := ready_word fun _ hh ↦ Or.inr (Or.inr hh)
    have h5 := (multiplier h3 h4 (fits hy ha hn hu)).more
      (Nat.le_add_left _ _ : b*(b+b*b) ≤ op b)
    refine (((ihx hm).both (ihy hn)).seq h5).more ?_
    have he : m+n-1 = (m-1)+(n-1)+1 := by have := hx.pos;have := hy.pos;omega
    rw [he,add_mul,add_mul,one_mul]
    exact le_rfl
  | more _ hm ih =>
    exact (ih (lt_of_le_of_lt (Nat.mul_le_mul_left _ hm) hb)).more
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hm _))

theorem test (h : Formula src n f) (k : Formula src n g)
    (ha : 0 < a) (hb : a*n < b)
    (hu : ∀ x ∈ src,∀ u,x u ≤ 2^a) (hw : ∀ x ∈ src,Ready S b x)
    (post : Bool → Bool) :
    Gates S (compareCost n b) {fun u ↦ post (decide (f u < g u))} := by
  let T := S ∪ (word b f ∪ word b g)
  have h1 : Ready T b f := ready_word fun _ hh ↦ Or.inr (Or.inl hh)
  have h2 : Ready T b g := ready_word fun _ hh ↦ Or.inr (Or.inr hh)
  have h3 : Gates T b {fun u ↦ decide (f u < g u)} :=
    comparator h1 h2 (Gates.const false) (fits h ha hb hu) (fits k ha hb hu)
  have h4 := (process h ha hb hu hw).both (process k ha hb hu hw)
  refine ((h4.seq h3).seq (Gates.gate Gates.new (Gates.const false) (Gates.const false)
    (fun z _ _ ↦ post z))).more ?_
  unfold compareCost
  rw [two_mul,add_mul]
  have h5 := Nat.mul_le_mul_right (op b) (Nat.sub_le n 1)
  omega

end Logic
end
end Capacity

