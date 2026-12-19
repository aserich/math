module

public import Capacity.Endpoints

/-! The two windows used by the half-line and the finite construction.
The offset is part of the output of the experiment. -/

@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

namespace Layout
variable {ι : Type} (w : ℕ) [NeZero w]

def average (u : Fin w → Messages ι) : Messages ι :=
  fun i b ↦ Ch.mix (FD.unif (Fin w)) (fun j ↦ u j i b)
def back (μ : ℕ → Messages ι) (z : ℕ) : Messages ι :=
  average w (fun j ↦ μ (z-j.val))
def forth (x : ℕ → Messages ι) (z : ℕ) : Messages ι :=
  average w (fun j ↦ receive (x (z+j.val)))

theorem average_mono {u v : Fin w → Messages ι} (h : ∀ j,u j ≤ v j) :
    average w u ≤ average w v :=
  fun i b ↦ Ch.mix_mono _ (fun j ↦ h j i b)

theorem average_upper {u : Fin w → Messages ι} {x : Messages ι} (h : ∀ j,u j ≤ x) :
    average w u ≤ x :=
  fun i b ↦ Ch.above_mix _ _ _ (fun j ↦ h j i b)

theorem average_lower {u : Fin w → Messages ι} {x : Messages ι} (h : ∀ j,x ≤ u j) :
    x ≤ average w u :=
  fun i b ↦ Ch.below_mix _ _ _ (fun j ↦ h j i b)

theorem back_mono : Monotone (back (ι:=ι) w) :=
  fun _ _ h _ ↦ average_mono _ (fun _ ↦ h _)
theorem forth_mono : Monotone (forth (ι:=ι) w) :=
  fun _ _ h _ ↦ average_mono _ (fun _ ↦ receive_mono (h _))

theorem back_anti {μ : ℕ → Messages ι} (h : Antitone μ) : Antitone (back w μ) :=
  fun _ _ hab ↦ average_mono _ (fun _ ↦ h (Nat.sub_le_sub_right hab _))

theorem forth_anti {x : ℕ → Messages ι} (h : Antitone x) : Antitone (forth w x) :=
  fun _ _ hab ↦ average_mono _ (fun _ ↦ receive_mono (h (Nat.add_le_add_right hab _)))

theorem back_lower {μ : ℕ → Messages ι} (h : Antitone μ) (z : ℕ) :
    μ z ≤ back w μ z := average_lower _ (fun _ ↦ h (Nat.sub_le _ _))
theorem forth_upper {x : ℕ → Messages ι} (h : Antitone x) (z : ℕ) :
    forth w x z ≤ receive (x z) := average_upper _ fun _ ↦ receive_mono (h (Nat.le_add_right _ _))

theorem scaled_mean (f : ℕ → ℝ) :
    (w:ℝ)*(FD.unif (Fin w)).E (fun j ↦ f j.val) = ∑ j ∈ range w,f j := by
  rw [FD.unif_E,Fintype.card_fin,Fin.sum_univ_eq_sum_range f,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne w))]

theorem average_Z (f : ℕ → Messages ι) (i : ι) (b : Bool) :
    (w:ℝ)*(average w (fun j ↦ f j.val) i b).Z = ∑ j ∈ range w,(f j i b).Z := by
  rw [average,Ch.Z_mix]
  exact scaled_mean w (fun j ↦ (f j i b).Z)

variable [Fintype ι] (P : Layout ι)

theorem weigh_mean (f : ℕ → ι → Bool → ℝ) :
    (w:ℝ)*P.weigh (fun i b ↦ (FD.unif (Fin w)).E (fun j ↦ f j.val i b)) =
      ∑ j ∈ range w,P.weigh (f j) := by
  refine Eq.trans ?_ (scaled_mean w (fun j ↦ P.weigh (f j)))
  congr 1
  simp only [weigh,FD.sum,FD.mul_left]

theorem average_E (f : ℕ → Messages ι) :
    (w:ℝ)*P.E (average w (fun j ↦ f j.val)) = ∑ j ∈ range w,P.E (f j) := by
  simp only [E,average,Ch.residual_mix]
  exact P.weigh_mean w (fun j i b ↦ (f j i b).residual fair)

theorem average_prior (f : ℕ → Messages ι) (e : Messages ι) :
    (w:ℝ)*P.U e (average w (fun j ↦ f j.val)) = ∑ j ∈ range w,P.U e (f j) := by
  simp only [U,average,Ch.gain_mix_prior]
  exact P.weigh_mean w (fun j i b ↦ (e i b).gain fair (f j i b))

theorem average_gain (f : ℕ → Messages ι) (e : Messages ι) :
    (w:ℝ)*P.U (average w (fun j ↦ f j.val)) e = ∑ j ∈ range w,P.U (f j) e := by
  simp only [U,average,Ch.gain_mix]
  exact P.weigh_mean w (fun j i b ↦ (f j i b).gain fair (e i b))

end Layout
end
end Capacity

