module
public import Profiles.Continuity

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable {Z : Type} {L : Filter Z} {w v : I → ℝ} {μ ν : Z → I → ℝ}
variable {d₀ : A → Slots T} {u : A → ℝ}

variable [Fintype X] [DecidableEq T] {s : ℝ}

theorem finite_weights (t : X → A) (f : A → ℝ) (s : ℝ) :
    HasSum (fun a => (count t a / s) * f a) ((∑ i, f (t i)) / s) := by
  convert (weighted t f).div_const s using 1
  funext i; ring

def Stock.of (d₀ : A → Slots T) (t : X → A) (h : 0 < s) : Stock d₀ :=
  ⟨fun i => (count t i:ℝ) / s,fun _ => div_nonneg (by positivity) h.le,
    (finite_weights t (fun i => (d₀ i).size) s).summable⟩

omit [DecidableEq T] in
theorem Stock.of_eval (d₀ : A → Slots T) (t : X → A) (h : 0 < s) (f : A → ℝ) :
    (Stock.of d₀ t h).eval f = (∑ i, f (t i)) / s :=
  (finite_weights t f s).tsum_eq

omit [DecidableEq T] in
theorem Stock.of_amount (d₀ : A → Slots T) (t : X → A) (h : 0 < s) :
    (Stock.of d₀ t h).amount = Fintype.card X / s := by
  simp [amount,of_eval]

theorem sum_pins (t : X → A) (d₀ : A → Slots T) (l : T) :
    (∑ i, (d₀ (t i)).qty l) = loadBy (d₀ ∘ t) l := by
  rw [loadBy,count_eq]
  have he : (∑ i : Pins (d₀ ∘ t), if colors (d₀ ∘ t) i = l then (1:ℝ) else 0) =
      (#{i | colors (d₀ ∘ t) i = l}:ℝ) := by simp
  rw [← he,Fintype.sum_sigma];rfl

theorem Stock.of_quota (d₀ : A → Slots T) (t : X → A) (h : 0 < s) (l : T) :
    (Stock.of d₀ t h).quota l = loadBy (d₀ ∘ t) l / s := by
  rw [quota,of_eval,sum_pins]

omit [DecidableEq T] in
theorem Stock.of_slots (d₀ : A → Slots T) (t : X → A) (h : 0 < s) :
    (Stock.of d₀ t h).slots = Fintype.card (Pins (d₀ ∘ t)) / s := by
  simp [slots,of_eval,Pins,Fintype.card_sigma]

variable [Fintype Q]

namespace Packet
variable (B : Packet T Q b)

def left (h : 0 < s) := Stock.of Owner.toSlots B.a h
def right (h : 0 < s) := Stock.of Check.toSlots B.r h

omit [DecidableEq T] in
theorem left_amount (h : 0 < s) : (B.left h).amount = B.d / s := by
  rw [left,Stock.of_amount,Fintype.card_fin]

omit [DecidableEq T] in
theorem right_amount (h : 0 < s) : (B.right h).amount = B.m / s := by
  rw [right,Stock.of_amount,Fintype.card_fin]

omit [DecidableEq T] in
theorem left_slots (h : 0 < s) : (B.left h).slots = B.k / s := by
  rw [left,Stock.of_slots,Fintype.card_congr B.wiring.vars.number,Fintype.card_fin]
omit [DecidableEq T] in
theorem right_slots (h : 0 < s) : (B.right h).slots = B.k / s := by
  rw [right,Stock.of_slots,Fintype.card_congr B.wiring.rows.number,Fintype.card_fin]

theorem left_quota (h : 0 < s) (l : T) : (B.left h).quota l = count B.t l / s := by
  rw [left,Stock.of_quota,← B.wiring.vars.count_eq]
theorem right_quota (h : 0 < s) (l : T) : (B.right h).quota l = count B.t l / s := by
  rw [right,Stock.of_quota,← B.wiring.rows.count_eq]

def active := ∀ l, 0 < count B.t l

def pop (hb : 1 ≤ b) (ht : B.active) (h : 0 < s) : Population T Q b where
  ge := hb
  left := B.left h
  right := B.right h
  pos l := by rw [left_quota];exact div_pos (by exact_mod_cast ht _) h
  balance l := by rw [left_quota,right_quota]

end Packet

end
end Profiles

