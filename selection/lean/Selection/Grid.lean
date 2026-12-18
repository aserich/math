module
public import Selection.PinGain

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

def grid (N : ℕ) (f : ℕ → ℝ) := (∑ i ∈ range N, f i) / N
def stepSize (N : ℕ) (h : ℝ) := h / N
def dose (N : ℕ) (h : ℝ) (i : ℕ) := (i:ℝ) * stepSize N h

variable {N n : ℕ} {h : ℝ} {f g : ℕ → ℝ}

theorem grid_add (N : ℕ) (f g : ℕ → ℝ) :
    grid N (fun j => f j + g j) = grid N f + grid N g := by
  rw [grid,grid,grid,sum_add_distrib,add_div]

theorem grid_sub (N : ℕ) (f g : ℕ → ℝ) :
    grid N (fun j => f j - g j) = grid N f - grid N g := by
  rw [grid,grid,grid,sum_sub_distrib,sub_div]

theorem grid_left (N : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    grid N (fun j => c * f j) = c * grid N f := by
  rw [grid,grid,← mul_sum,mul_div_assoc]

theorem grid_right (N : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    grid N (fun j => f j * c) = grid N f * c := by
  rw [grid,grid,← sum_mul,div_mul_eq_mul_div]

theorem grid_sum {I : Type*} (N : ℕ) (s : Finset I) (f : ℕ → I → ℝ) :
    grid N (fun j => ∑ i ∈ s, f j i) = ∑ i ∈ s, grid N (fun j => f j i) := by
  simp only [grid,← sum_div]
  rw [sum_comm]

theorem grid_le (h : ∀ i < N, f i ≤ g i) : grid N f ≤ grid N g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i hi => h i (mem_range.mp hi)) (by positivity)

theorem grid_eq (h : ∀ i < N, f i = g i) : grid N f = grid N g :=
  congrArg (· / (N:ℝ)) (sum_congr rfl fun i hi => h i (mem_range.mp hi))

theorem grid_tel (N : ℕ) (f : ℕ → ℝ) :
    grid N (fun i => f (i+1) - f i) = (f N - f 0) / N := by
  rw [grid,sum_range_sub]

theorem grid_shift (N j : ℕ) (f : ℕ → ℝ) :
    grid N (fun i => f (i+j) - f i) = (∑ i ∈ range j, (f (i+N) - f i)) / N := by
  have he : (∑ i ∈ range (j+N), f i) = ∑ i ∈ range (N+j), f i := by rw [Nat.add_comm]
  rw [sum_range_add,sum_range_add] at he
  rw [grid,sum_sub_distrib,sum_sub_distrib]
  congr 1
  simp_rw [Nat.add_comm j,Nat.add_comm N] at he
  linarith

theorem grid_shift_bound (N j : ℕ) {f : ℕ → ℝ} {c : ℝ}
    (h : ∀ i, f i ∈ Set.Icc 0 c) :
    grid N (fun i => f (i+j)-f i) ≤ (j:ℝ) * c / N := by
  rw [grid_shift]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : ∑ _ ∈ range j, c = (j:ℝ) * c := by simp
  rw [← he]
  exact sum_le_sum fun i _ => (sub_le_self _ (h i).1).trans (h _).2

theorem step_nn (N : ℕ) (hh : 0 ≤ h) : 0 ≤ stepSize N h := div_nonneg hh (by positivity)
theorem dose_nn (N : ℕ) (hh : 0 ≤ h) (i : ℕ) : 0 ≤ dose N h i :=
  mul_nonneg (by positivity) (step_nn N hh)

theorem dose_add (N : ℕ) (h : ℝ) (i j : ℕ) :
    dose N h (i+j) = dose N h i + dose N h j := by simp [dose,add_mul]

theorem dose_step (N : ℕ) (h : ℝ) (i : ℕ) :
    dose N h (i+1) = dose N h i + stepSize N h := by rw [dose_add];simp [dose]

variable [NeZero N]

theorem cast_pos (N : ℕ) [NeZero N] : 0 < (N:ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)

theorem grid_fin (N : ℕ) [NeZero N] (f : ℕ → ℝ) :
    grid N f = (Dist.uniform (Fin N)).E (fun j => f j) := by
  rw [grid,Dist.uniform_E,Fin.sum_univ_eq_sum_range,Fintype.card_fin]

@[simp] theorem grid_const (N : ℕ) [NeZero N] (c : ℝ) : grid N (fun _ => c) = c := by
  rw [grid_fin,Dist.const]

theorem grid_mean (N : ℕ) [NeZero N] : Mean (grid N) := by
  rw [show grid N = draw (Dist.uniform (Fin N)) Fin.val from funext (grid_fin N)]
  exact draw_mean _ _

theorem grid_bound {c : ℝ} (h : ∀ i < N, f i ≤ c) : grid N f ≤ c :=
  (grid_le (g := fun _ => c) h).trans_eq (grid_const _ _)

theorem grid_nonneg (h : ∀ i < N, 0 ≤ f i) : 0 ≤ grid N f :=
  (grid_const N 0).symm.trans_le (grid_le h)

theorem dose_last (N : ℕ) [NeZero N] (h : ℝ) : dose N h N = h :=
  mul_div_cancel₀ _ (cast_pos N).ne'

theorem dose_le (hh : 0 ≤ h) (hi : n ≤ N) : dose N h n ≤ h :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (step_nn N hh)).trans_eq (dose_last N h)

theorem step_mul_le (hh : 0 ≤ h) (hn : n ≤ N) : stepSize N h * n ≤ h :=
  (mul_comm _ _).trans_le (dose_le hh hn)

theorem dose_multiple (m n : ℕ) [NeZero n] (h : ℝ) :
    dose (m*n) h n = h / m := by
  rw [dose,stepSize,Nat.cast_mul,← div_div, mul_div_cancel₀ _ (cast_pos n).ne']

end
end Selection

