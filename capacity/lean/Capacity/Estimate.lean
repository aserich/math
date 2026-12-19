module

public import Capacity.Histogram

/-! Smoothing the histogram, and uniform control of all channel entries.
The pilot sample for a row is independent of every payload symbol. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section
namespace Training

def reps (h r s : ℕ) := (2*h*r)^2*15^s
theorem reps_pos {h r : ℕ} (hh : 0 < h) (hr : 0 < r) (s : ℕ) :
    0 < reps h r s := by unfold reps; positivity

variable {Y : Type} [Fintype Y] [Nonempty Y] {h m : ℕ}

def hist (u : Fin m → Y) : Freq Y m := ⟨count u,total u⟩

def smooth (h : ℕ) [NeZero m] (v : Freq Y m) : FD Y :=
  (FD.coin (share h) (share_range h)).bind (fun b ↦ if b then v.law else FD.unif Y)

def θ (h r : ℕ) : ℝ := ((2:ℝ)*h*r)⁻¹

theorem smooth_le (q : FD Y) (u : Fin m → Y) (z : Y) (hh : 0 < h) [NeZero m]
    (he : (m:ℝ)*(q z - 2*θ h (Fintype.card Y)) ≤ count u z) :
    share h*q z ≤ smooth h (hist u) z := by
  rw [smooth,FD.bind_apply,FD.coin_E]
  change share h*q z ≤ share h*((count u z:ℝ)/m) + (1-share h)*(Fintype.card Y:ℝ)⁻¹
  have ha := mul_le_mul_of_nonneg_left ((le_div_iff₀
    (Nat.cast_pos.mpr (NeZero.pos m) : (0:ℝ) < m)).mpr ((mul_comm _ _).trans_le he))
      (share_range h).1
  have hx : share h * (2*θ h (Fintype.card Y)) =
      (1-share h)*(Fintype.card Y:ℝ)⁻¹ := by
    unfold share θ
    field_simp
    ring
  linarith only [ha,hx]

theorem single_tail (q : FD Y) (z : Y) (hh : 0 < h) (s : ℕ) :
    (FD.pi (fun _ : Fin (reps h (Fintype.card Y) s) ↦ q)).E
      (fun u ↦ flag (count u z < (reps h (Fintype.card Y) s:ℝ)*
        (q z - 2*θ h (Fintype.card Y)))) ≤ (1/2:ℝ)^(15^s) := by
  have ht : 0 < θ h (Fintype.card Y) := by unfold θ;positivity
  refine (tail q z _ ht _).trans ?_
  have he : -(reps h (Fintype.card Y) s:ℝ)*θ h (Fintype.card Y)^2 =
      (15^s:ℕ)*(-1:ℝ) := by
    unfold θ reps
    push_cast
    field_simp
  rw [he,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (exp_pos _).le
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])

variable {A : Type} [Fintype A] [DecidableEq A]
abbrev Samples (A Y : Type) (m : ℕ) := A → Fin m → Y
def law (q : A → FD Y) (m : ℕ) := FD.pi fun a ↦ FD.pi (fun _ : Fin m ↦ q a)
def estimate (h : ℕ) [NeZero m] (u : Samples A Y m) := fun a ↦ smooth h (hist (u a))
def Good (q : A → FD Y) (h : ℕ) [NeZero m] (u : Samples A Y m) :=
  ∀ a z,share h*q a z ≤ estimate h u a z

omit [DecidableEq A] in
theorem bad (q : A → FD Y) (hh : 0 < h) [NeZero m] (u : Samples A Y m) :
    flag (¬ Good q h u) ≤
      ∑ a,∑ z,flag (count (u a) z < (m:ℝ)*(q a z-2*θ h (Fintype.card Y))) := by
  let f := fun a z ↦ count (u a) z < (m:ℝ)*(q a z-2*θ h (Fintype.card Y))
  have he : ¬ Good q h u → ∃ a,∃ z, f a z := by
    intro hn
    by_contra! hbad
    exact hn fun a z ↦ smooth_le _ _ _ hh (not_lt.mp (hbad a z))
  exact (flag_mono he).trans ((flag_any _).trans (sum_le_sum fun _ _ ↦ flag_any _))

theorem estimation (q : A → FD Y) (hh : 0 < h) (s : ℕ)
    [NeZero (reps h (Fintype.card Y) s)] :
    (law q (reps h (Fintype.card Y) s)).E (fun u ↦ flag (¬ Good q h u)) ≤
      Fintype.card A*(Fintype.card Y*(1/2:ℝ)^(15^s)) := by
  let m := reps h (Fintype.card Y) s
  refine ((law q m).mono (bad q hh)).trans ?_
  rw [FD.sum]
  refine le_trans (b:=∑ _a : A,Fintype.card Y*(1/2:ℝ)^(15^s)) ?_ (by simp)
  apply sum_le_sum
  intro a _
  rw [FD.sum]
  refine le_trans (b:=∑ _z : Y,(1/2:ℝ)^(15^s)) ?_ (by simp)
  apply sum_le_sum
  intro z _
  refine Eq.trans_le (FD.pi_E_coord (fun i ↦ FD.pi (fun _ : Fin m ↦ q i)) a (fun v ↦
    flag (count v z < (m:ℝ)*(q a z - 2*θ h (Fintype.card Y))))) ?_
  exact single_tail (q a) z hh s

end Training
end
end Capacity

