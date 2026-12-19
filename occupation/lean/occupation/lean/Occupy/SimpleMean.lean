module
public import Occupy.Distribution

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {L h : ℕ} {e : Wire A}
open scoped Classical

theorem drift_one (P : Params r s d) :
    -drift d (r+s) 1 = ((d:ℝ)-1)/2 := by
  have hh : (3:ℝ) ≤ (↑(r+s : ℕ):ℝ) := by exact_mod_cast P.hk
  have hv : (↑(r+s : ℕ):ℝ)-1 ≠ 0 := by linarith
  rw [drift,activity,sum_range_one,intensity_one,signal]
  simp only [zero_add,Nat.cast_one,pow_one,mul_one]
  field_simp

theorem simple_mean (P : Params r s d) :
    Tendsto (fun n => av (graphs n (d*n/(r+s)) d (r+s)) (graphZ r) /
      exp (n * density r s d)) (indices r s d) (𝓝 (exp (((d:ℝ)-1)/2) * √(d:ℝ))) := by
  have ht := (tiltMass_limit P 1).mul (front_batch P)
  rw [drift_one P] at ht
  refine index_limit P (fun n m => av (graphs n m d (r+s)) (graphZ r) /
    exp (n * density r s d)) (ht.congr fun X => ?_)
  have he : av (simples X) (Z X) = av (graphs X.n X.m d (r+s)) (graphZ r) := by
    rw [← simple_average]
    exact av_congr fun e he => (graphZ_wire (A:=X) ((mem_filter.mp he).2)).symm
  have hp := firstZ_pos X
  rw [firstZ_formula P] at hp
  have hu := pos_of_mul_pos_left hp (exp_pos _).le
  change tiltMass 1 X * front d X.a X.b = _
  unfold tiltMass Y
  rw [av_div,avoid_simple,he,firstZ_formula P]
  field_simp
end
end Occupy
