module

public import Capacity.Locality
public import Capacity.Estimate
public import Capacity.Reliability

/-! Robustness of the entire message tuple under an estimated table.
First change the law for a single decision, then take the union. -/
@[expose] public section
namespace Capacity
open Real Finset Training
noncomputable section

namespace Net
variable {ι : Type} [Fintype ι] [DecidableEq ι] (N : Net ι)
    {Y : Type} [Fintype Y]

def accuracy (t : ℕ) := N.P.resolution + 2*N.P.growth^t
def repeats (t s : ℕ) (Y : Type) [Fintype Y] := reps (N.accuracy t) (Fintype.card Y) s

theorem accuracy_pos (t : ℕ) : 0 < N.accuracy t :=
  Nat.add_pos_right _ (Nat.mul_pos (by decide) (pow_pos N.P.growth_pos _))

instance (t s : ℕ) (Y : Type) [Fintype Y] [Nonempty Y] : NeZero (N.repeats t s Y) :=
  ⟨(reps_pos (N.accuracy_pos t) Fintype.card_pos _).ne'⟩

def trainedBound (M : ι → ℕ) (s : ℕ) (Y : Type) [Fintype Y] :=
  Fintype.card N.P.Visible*(Fintype.card Y*(1/2:ℝ)^(15^s)) +
  Fintype.card (Index M)*(exp 1*N.errBound s)

namespace Code
variable {N : Net ι} {M : ι → ℕ} (C : N.Code M)
    (p q : N.P.Visible → FD Y)

def useTable (t : ℕ) :=
  C.matched (Ch.table q) (N.rounded (Ch.table q)) t

theorem mismatch (t : ℕ) (h : ∀ a z,share (N.accuracy t)*p a z ≤ q a z) :
    C.block (Ch.table p) (C.useTable q t) ≤
    Fintype.card (Index M)*(exp 1*C.block (Ch.table q) (C.useTable q t)) := by
  let f := C.useTable q t
  unfold block
  rw [← FD.mul_left,← FD.mul_left]
  apply FD.mono
  intro b
  let P := fun l ↦ p (C.input b l).1
  let Q := fun l ↦ q (C.input b l).1
  let g := fun j : Index M ↦ fun y ↦ flag (f y j.1 j.2 ≠ b j.1 j.2)
  let r := fun y ↦ flag (f y ≠ b)
  have he (y) : r y ≤ ∑ j,g j y := by
    have hu : f y ≠ b → ∃ j : Index M, f y j.1 j.2 ≠ b j.1 j.2 := by
      intro hn
      by_contra! hh
      exact hn (funext fun i ↦ funext fun k ↦ hh ⟨i,k⟩)
    exact (flag_mono hu).trans (flag_any _)
  refine ((FD.pi P).mono he).trans ?_
  rw [FD.sum,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun j _ ↦ ?_
  obtain ⟨s,hs,hh⟩ := C.locality (Ch.table q) (N.rounded (Ch.table q)) t j.1 j.2
  have ha : Reads s (g j) := by
    intro x y heq
    exact congrArg (fun z ↦ flag (z ≠ b j.1 j.2)) (hh x y heq)
  refine (Reads.transfer P Q (N.accuracy_pos t) (hs.trans (Nat.le_add_left _ _))
    (fun _ ↦ h _) (g j) (fun _ ↦ flag_nn _) ha).trans ?_
  exact mul_le_mul_of_nonneg_left ((FD.pi Q).mono fun _ ↦
    flag_mono (fun hn ht ↦ hn (congrArg (fun u ↦ u j.1 j.2) ht))) (exp_pos 1).le

theorem robust {t s : ℕ} (hC : C.Protected t s)
    (hp : N.P.Meets (Ch.table p) 10)
    (h : ∀ a z,share (N.accuracy t)*p a z ≤ q a z) :
    C.block (Ch.table p) (C.useTable q t) ≤ Fintype.card (Index M)*(exp 1*N.errBound s) := by
  have hq : N.P.Meets (Ch.table q) 8 := by
    rw [show (8:ℝ)=10-2 by norm_num]
    exact N.P.weaken (Nat.le_add_right _ _ : N.P.resolution ≤ N.accuracy t)
      le_rfl hp (fun _ ↦ Ch.gain_dominated _ _ p q (share_range _) h)
  exact (C.mismatch p q t h).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hC _ hq) (exp_pos 1).le) (by positivity))

variable [Nonempty Y]
abbrev Record (N : Net ι) (Y : Type) [Fintype Y] (t s : ℕ) :=
  Samples N.P.Visible Y (N.repeats t s Y)

def train (t s : ℕ) (u : Record N Y t s) :=
  C.useTable (estimate (N.accuracy t) u) t

theorem trained {t s : ℕ} (hC : C.Protected t s) (hp : N.P.Meets (Ch.table p) 10) :
    (law p (N.repeats t s Y)).E (fun u ↦ C.block (Ch.table p) (C.train t s u)) ≤
      N.trainedBound M s Y := by
  let a := Fintype.card (Index M)*(exp 1*N.errBound s)
  have ha : 0 ≤ a := mul_nonneg (by positivity) (mul_nonneg (exp_pos _).le (N.error_nn s))
  have hh (u : Record N Y t s) : C.block (Ch.table p) (C.train t s u) ≤
      flag (¬ Good p (N.accuracy t) u)+a := by
    by_cases h : Good p (N.accuracy t) u
    · exact (C.robust p _ hC hp h).trans (le_add_of_nonneg_left (flag_nn _))
    rw [flag_one h]
    exact le_trans (FD.le _ fun _ ↦ FD.le _ fun _ ↦ flag_le _) (le_add_of_nonneg_right ha)
  refine ((law p (N.repeats t s Y)).mono hh).trans ?_
  rw [FD.add,FD.const]
  have : NeZero (reps (N.accuracy t) (Fintype.card Y) s) :=
    inferInstanceAs (NeZero (N.repeats t s Y))
  exact add_le_add_left (estimation p (N.accuracy_pos t) s) a

end Code
end Net
end
end Capacity

