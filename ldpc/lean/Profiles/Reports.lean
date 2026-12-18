module
public import Inference.Basic
public import Sockets.Change

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}

/-- Finite experiments represented by likelihood vectors under a reference
    law. Multiplication means taking reports independently given the state. -/
structure Report (S : Type) where
  rate : Rate S
  ok : ∃ b, Block rate b

namespace Report

theorem ext {C D : Report S} (e : C.rate = D.rate) : C = D := by
  cases C; cases D; congr

def bound (C : Report S) := C.ok.choose
theorem block (C : Report S) : Block C.rate C.bound := C.ok.choose_spec

instance : CommMonoid (Report S) where
  one := ⟨skipObs,1,blank le_rfl⟩
  mul C D := ⟨C.rate ⋆ₛ D.rate,_,C.block.times D.block⟩
  one_mul C := ext (skip_together C.rate)
  mul_one C := ext (together_skip C.rate)
  mul_assoc C D E := ext (together_assoc C.rate D.rate E.rate)
  mul_comm C D := ext (C.block.exchange D.block)

@[simp] theorem rate_one : (1 : Report S).rate = skipObs := rfl
@[simp] theorem rate_mul (C D : Report S) : (C * D).rate = C.rate ⋆ₛ D.rate := rfl

def read (v : T → S) : Report S →* Report T where
  toFun C := ⟨pull C.rate v,_,C.block.map v⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem rate_read (v : T → S) (C : Report S) : (read v C).rate = pull C.rate v := rfl
theorem read_id (C : Report S) : read id C = C := rfl

theorem twice (v : T → S) (w : U → T) (C : Report S) :
    read w (read v C) = read (v ∘ w) C := rfl

theorem product (C : Fin n → Report S) :
    (∏ i, C i).rate = stack (fun i => (C i).rate) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ,rate_mul,ih,stack_next]
    rfl

theorem expand (C : Fin n → Report S) (v : Fin n → T → S) :
    (∏ i, read (v i) (C i)).rate = stack (fun i => pull (C i).rate (v i)) :=
  product _

end Report

inductive Quantity
| divergence
| information

namespace Quantity
open Inference
variable [Fintype S] [Fintype T]
def pay (mode : Quantity) (p : Prob S) (C : Report S) : ℝ :=
  match mode with
  | .divergence => gain C.rate p
  | .information => info p C.rate

variable (q : Quantity)
theorem pullback (p : Prob T) (v : T → S) (C : Report S) :
    q.pay p (Report.read v C) = q.pay (p.image v) C := by
  cases q
  · exact gain_pull C.rate v p
  · exact information_pull C.rate v p

theorem empty (p : Prob S) : q.pay p 1 = 0 := by
  cases q
  · exact gain_skip _
  · exact info_skip _

theorem add_one (p : Prob S) (C D : Report S) (h : Block D.rate b) :
    |q.pay p (C*D) - q.pay p C| ≤ 4*b := by
  have he := ((Change.erase h).pre C.block).gain (C.block.times h)
    (C.block.times (blank (b := 1) le_rfl)) p
  rw [together_skip] at he
  cases q
  · exact he.trans (by linarith [h.ge])
  simp only [pay,info,Report.rate_mul,known_both C.block.toChan h.toChan]
  have hw : |known p D.rate| ≤ 2*b := by
    rw [known_atoms]
    have hb (i : S) : |gain D.rate (atom i)| ≤ 2*b := by
      simpa using (Change.erase h).gain h (blank (b := 1) le_rfl) (atom i)
    exact abs_le.mpr ⟨(p.const _).symm.trans_le (p.mono fun i => (abs_le.mp (hb i)).1),
      (p.mono fun i => (abs_le.mp (hb i)).2).trans_eq (p.const _)⟩
  rw [abs_le] at he hw ⊢
  constructor <;> linarith

end Quantity

end
end Profiles

