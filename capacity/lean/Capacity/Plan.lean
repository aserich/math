module

public import Capacity.Universal
public import Capacity.Matrices

/-! A sequence of finite networks for a fixed rate backoff. -/
@[expose] public section
namespace Capacity
open Filter Real
noncomputable section

structure Plan (ι : Type) [Fintype ι] where
  P : Layout ι
  F : Band
  J : ℕ
  T : ℕ
  steps : P.Steps 4 F.w F.L J T

namespace Plan
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Plan ι)

def rounds (s : ℕ) := A.T+s
def copies (s : ℕ) : ℕ := 2^(2^(A.rounds s))
instance (s : ℕ) : NeZero (A.copies s) := ⟨by unfold copies; positivity⟩
def net (s : ℕ) : Net ι :=
  ⟨A.P,A.F,4*A.rounds s,Lift.cover A.P.Palette (4*A.rounds s) (A.copies s)⟩
def size (s : ℕ) := Fintype.card (A.net s).Loc
def error (s : ℕ) := (A.net s).errBound s

theorem available (s : ℕ) {M : ι → ℕ} (hm : (A.net s).Room M) :
    ∃ C : (A.net s).Code M,C.Protected (A.rounds s) s :=
  (A.net s).universal hm A.steps s le_rfl

omit [DecidableEq ι]

theorem size_low (s : ℕ) : 2^(2^A.rounds s) ≤ A.size s := by
  rw [size,Net.card_loc]
  refine le_trans (b:=Fintype.card (A.net s).H.G) ?_
    (Nat.le_mul_of_pos_left _ (NeZero.pos _))
  exact (Lift.size A.P.Palette (4*A.rounds s) (A.copies s)).1

theorem size_pos (s : ℕ) : 0 < A.size s := Fintype.card_pos

theorem size_grows : Tendsto A.size atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro s
  exact le_trans (Nat.le_add_left _ _ : s ≤ A.rounds s)
    ((Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le).trans (A.size_low s))

theorem mod_upper (C : Type) [Fintype C] (t : ℕ) :
    Lift.modulus C (4*t) ≤ 2^(2 + Lift.base C*(4*t)) := by
  rw [Lift.modulus,pow_add,pow_mul (2:ℕ)]
  have h := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=Lift.base C)).le (4*t)
  have he := Nat.one_le_pow (4*t) (Lift.base C) Lift.base_pos
  omega

def overhead := (A.F.L+4*(2+4*Lift.base A.P.Palette)+1)*2^A.T

theorem size_high (s : ℕ) : A.size s ≤ 2^(A.overhead*2^s) := by
  let t := A.rounds s
  let c := Lift.base A.P.Palette
  let b := 2+c*(4*t)
  have hu : Fintype.card (A.net s).H.G ≤ (2^b)^4 * 2^(2^t) :=
    (Lift.size A.P.Palette (4*t) (A.copies s)).2.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (mod_upper A.P.Palette t) 4))
  rw [size,Net.card_loc]
  refine (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=A.F.L)).le hu).trans ?_
  rw [← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have he : A.overhead*2^s = (A.F.L+4*(2+4*c)+1)*2^t := by
    unfold overhead t rounds c
    rw [mul_assoc,pow_add]
  rw [he]
  have ht := Nat.lt_two_pow_self (n:=t)
  have hn := Nat.le_mul_of_pos_right A.F.L (show 0 < 2^t by positivity)
  unfold b
  linarith only [hn,ht,Nat.mul_le_mul_left c ht.le]

end Plan
end
end Capacity

