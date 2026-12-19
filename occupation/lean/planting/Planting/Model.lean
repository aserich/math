module
public import Planting.Second

@[expose] public section
namespace Occupy.Statement
open Finset Filter Topology Real Planting
open scoped Classical
noncomputable section

variable {r s n m d k h : ℕ}

/-- The event A_h, with the convention that a parallel pair has length one. -/
def allowed (n m d k h : ℕ) :=
  univ.filter (NoCycles h : Matching n m d k → Prop)

def avgZ (r n m d k h : ℕ) := av (allowed n m d k h) (socketSolutions r)

def density (r h : ℕ) (e : Matching n m d k) :=
  socketSolutions r e / avgZ r n m d k h

abbrev Instance (d k n : ℕ) := Matching n (d*n/k) d k

/-- Uniform law conditioned on the girth restriction. -/
def uniformLaw (h : ℕ) (E : Instance d k n → Prop) :=
  prob (allowed n (d*n/k) d k h) E

/-- Sample a compatible wiring and solution uniformly as a pair, then forget
the solution. The weight is the number of admissible solutions of that wiring. -/
def plantedLaw (r h : ℕ) (E : Instance d k n → Prop) :=
  let S := allowed n (d*n/k) d k h
  (∑ e ∈ S, if E e then socketSolutions r e else 0) / ∑ e ∈ S, socketSolutions r e

theorem socket_nonneg (r : ℕ) (e : Matching n m d k) : 0 ≤ socketSolutions r e :=
  Nat.cast_nonneg _

theorem density_nonneg (r h : ℕ) (e : Matching n m d k) : 0 ≤ density r h e :=
  div_nonneg (socket_nonneg _ _) (av_nonneg fun _ _ => socket_nonneg _ _)

theorem planting_eq (r h : ℕ) (E : Instance d k n → Prop) :
    plantedLaw r h E = av (allowed n (d*n/k) d k h)
      (fun e => if E e then density r h e else 0) := by
  let S := allowed n (d*n/k) d k h
  have he (e) : (if E e then density r h e else 0) =
      (if E e then socketSolutions r e else 0) / avgZ r n (d*n/k) d k h := by
    split <;> simp [density]
  simp only [he,av_div]
  unfold plantedLaw avgZ av
  dsimp only
  by_cases hz : S.card = 0
  · have hh : allowed n (d*n/k) d k h = ∅ := card_eq_zero.mp hz
    simp [hh]
  exact (div_div_div_cancel_right₀ (by exact_mod_cast hz : (S.card:ℝ) ≠ 0) _ _).symm

theorem avgZ_eq (h : ℕ) (X : Batch r s d) :
    avgZ r X.n X.m d (r+s) h = av (avoid h X) (Z X) :=
  av_congr fun e _ => socket_eq X e

theorem density_eq (h : ℕ) (X : Batch r s d) (e : Wire X) :
    density r h e = normalized h X e := by
  rw [density,avgZ_eq h X,socket_eq X]
  rfl

theorem positive_support (P : Params r s d) (h : ℕ) :
    ∀ᶠ n in sizes r s d, (allowed n (d*n/(r+s)) d (r+s) h).Nonempty ∧
      0 < avgZ r n (d*n/(r+s)) d (r+s) h := by
  refine indices_pass P (p:=fun n m => (allowed n m d (r+s) h).Nonempty ∧
    0 < avgZ r n m d (r+s) h) ?_
  filter_upwards [many_avoid P h,(tiltMass_limit P h).eventually (lt_mem_nhds (exp_pos _))]
    with X H Hp
  refine ⟨H,?_⟩
  rw [avgZ_eq h X]
  unfold tiltMass Y at Hp
  rw [av_div] at Hp
  rw [lt_div_iff₀ (firstZ_pos X),zero_mul] at Hp
  exact Hp

end
end Occupy.Statement
