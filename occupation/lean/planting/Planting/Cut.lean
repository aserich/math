module
public import Occupy.Configuration

@[expose] public section
namespace Occupy.Planting
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d h L : ℕ} {A : Batch r s d}

/-- Exclude the first h lengths while keeping the later weights unbounded. -/
def cut (h : ℕ) (u : ℕ → ℝ) (i : ℕ) := if i ≤ h then -1 else u i

theorem on_avoid {e : Ports n d ≃ Ports m k} (hn : NoCycles h e) (u : ℕ → ℝ) (L : ℕ) :
    generating (h+L) (cut h u) e = generating (h+L) u e := by
  rw [group_cycles hn,group_cycles hn]
  exact prod_congr rfl fun i _ => by rw [cut, ite_eq_right (by omega)]

theorem square_pgf (L : ℕ) (u : ℕ → ℝ) (e : Ports n d ≃ Ports m k) :
    (generating L u e)^2 = generating L (fun i => (1+u i)^2-1) e := by
  simp [generating, ← prod_pow]

theorem cut_activity (d k h L : ℕ) (u : ℕ → ℝ) :
    activity d k 1 (h+L) (cut h u) =
      activity d k 1 h (fun _ => -1) + (activity d k 1 (h+L) u - activity d k 1 h u) := by
  unfold activity
  rw [sum_range_add,sum_range_add]
  rw [add_sub_cancel_left]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [cut, ite_eq_left (show i+1 ≤ h from mem_range.mp hi)]
  · exact sum_congr rfl fun i _ => by rw [cut, ite_eq_right (by omega)]

/-- A nonisolated cycle can affect the exclusion test, but its contribution is
controlled by the square of the *cut* generating function times its probability. -/
theorem spacing_error (X : Batch r s d) (h L : ℕ) (u : ℕ → ℝ) :
    |av univ (generating (h+L) (cut h u) : Wire X → ℝ) -
        av univ (fun e => if e ∈ avoid h X then generating (h+L) u e else 0)| ≤
      √(av univ (generating (h+L) (fun i => (1+cut h u i)^2-1) : Wire X → ℝ) *
        prob (univ : Finset (Wire X)) (fun e => ¬Spaced (h+L) e)) := by
  let G := (generating (h+L) (cut h u) : Wire X → ℝ)
  let I := fun e : Wire X => if ¬Spaced (h+L) e then (1:ℝ) else 0
  rw [← av_sub]
  refine (av_abs _ _).trans ((av_mono (g:=fun e => |G e| * I e) ?_).trans ?_)
  · intro e _
    by_cases hn : NoCycles h e
    · simp [avoid,hn,on_avoid hn,I]
      split <;> simp
    simp only [avoid,mem_filter,mem_univ,true_and,ite_eq_right hn,sub_zero]
    by_cases he : Spaced (h+L) e
    · rw [exclusion_zero he hn (cut h u) (fun i hi => ite_eq_left hi),abs_zero]
      simp [I,he]
    simp [I,G,he]
  · have H := av_cauchy univ (fun e => |G e|) I
    have hI (e) : I e ^2 = I e := by unfold I; split <;> norm_num
    simp only [sq_abs,hI] at H
    unfold G at H
    simp only [square_pgf] at H
    have hprob : prob (univ : Finset (Wire X)) (fun e => ¬Spaced (h+L) e) = av univ I :=
      av_congr fun e _ => by by_cases hs : Spaced (h+L) e <;> simp [I, hs]
    rw [hprob]
    exact le_sqrt_of_sq_le H

theorem conditional_pgf (P : Params r s d) (h L : ℕ) (u : ℕ → ℝ) :
    Tendsto (fun X => av (avoid h X) (generating (h+L) u)) (large r s d)
     (𝓝 (exp (activity d (r+s) 1 (h+L) u - activity d (r+s) 1 h u))) := by
  let G (X : Batch r s d) := av univ (generating (h+L) (cut h u) : Wire X → ℝ)
  let H (X : Batch r s d) := av univ
    (fun e => if e ∈ avoid h X then generating (h+L) u e else 0)
  have he := ((ordinary_generating P (h+L) (fun i => (1+cut h u i)^2-1)).mul
    (spacing_limit P (h+L))).sqrt
  rw [mul_zero,sqrt_zero] at he
  have E : Tendsto (fun X => G X - H X) (large r s d) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [neg_zero] using he.neg) he ?_ ?_
    · exact fun X => (abs_le.mp (spacing_error X h L u)).1
    exact fun X => (abs_le.mp (spacing_error X h L u)).2
  have hh : Tendsto H (large r s d) (𝓝 (exp (activity d (r+s) 1 (h+L) (cut h u)))) := by
    have z := (ordinary_generating P (h+L) (cut h u)).sub E
    rw [sub_zero] at z
    exact z.congr fun X => sub_sub_cancel (G X) _
  have g := hh.div (avoid_limit P h) (exp_pos _).ne'
  rw [cut_activity,exp_add,noRate,mul_div_cancel_left₀ _ (exp_pos _).ne'] at g
  refine g.congr fun X => ?_
  rw [av_leave (Wire X)]
  exact congrArg (· / prob univ (fun e => e ∈ avoid h X))
    (av_congr fun e _ => by by_cases hn : e ∈ avoid h X <;> simp [hn])

end
end Occupy.Planting
