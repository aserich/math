module
public import Planting.Orders

@[expose] public section
namespace Occupy.Dual
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d h L : ℕ} {A : Batch r s d}

def reference (d : ℕ) := if d = 2 then (1:ℝ)/4 else (d-1:ℝ)/2

theorem drift_two (P : Params r s 2) :
    -drift 2 (r+s) 2 = 1/4 := by
  have hh : (3:ℝ) ≤ (↑(r+s : ℕ):ℝ) := by exact_mod_cast P.hk
  have hv : (↑(r+s : ℕ):ℝ)-1 ≠ 0 := by linarith
  rw [drift,activity,sum_range_succ,sum_range_one,intensity_one,intensity_one,signal,signal]
  norm_num
  push_cast at hv
  field_simp
  ring

theorem first_mean (P : Params r s d) :
    Tendsto (fun m => av (families (m*(r+s)/d) m d (r+s)) (factors r) /
      exp (↑(m*(r+s)/d : ℕ) * density r s d)) (orders r (r+s) d)
      (𝓝 (exp (reference d) * √(d:ℝ))) := by
  have ht := (retain_tilt P).mul (front_batch P)
  have he : -drift d (r+s) (start d) = reference d := by
    unfold reference start
    split
    next hd => subst d; exact drift_two P
    next => exact drift_one P
  rw [he] at ht
  refine on_orders P (fun n m => av (families n m d (r+s)) (factors r) /
    exp (n*density r s d)) (ht.congr fun X => ?_)
  have hp := firstZ_pos X
  rw [firstZ_formula P] at hp
  have hu := pos_of_mul_pos_left hp (exp_pos _).le
  unfold Y
  rw [av_div,firstZ_formula P,average_eq]
  field_simp

theorem below (P : Params r s d) (sub : (d:ℝ) < critical r s) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun X => prob (families X.n X.m d (r+s)) (fun E => accurate X ε (factors r E)))
       (large r s d) (𝓝 1) := by
  have hh := (pass P _ (wiring_error P sub hε)).const_sub 1
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [retained_ne P] with X hx
  rw [prob_compl hx,sub_sub_cancel]
  exact events_eq X (accurate X ε)

theorem above (P : Params r s d) (sup : critical r s < d) :
    Tendsto (fun X => prob (families X.n X.m d (r+s)) (fun E => 0 < factors r E))
       (large r s d) (𝓝 0) :=
  (pass P _ (no_solution_high P sup)).congr fun X => events_eq X (fun z => 0 < z)

end
end Occupy.Dual
