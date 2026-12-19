module
public import OddSpin.TimeGrid

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Summing the displacement estimate over even orders -/

open Clock Set Moment
variable {x y : Box forest} {u v : ℕ → Box forest} {d : ℝ} {W : Warp}

lemma dist_congr (h : Same x y) (z : Box forest) (i : ℕ) : distAt x z i = distAt y z i :=
  integral_congr_ae ((h i).mono fun _ he => congrArg (fun t : ℝ => |t - _|) he)

lemma dist_limit (hu : ∀ n, Cube (u n)) (hv : ∀ n, Cube (v n)) (hx : Cube x) (hy : Cube y)
    (h : Approaches u x) (g : Approaches v y) (i : ℕ) :
    Tendsto (fun n => distAt (u n) (v n) i) atTop (𝓝 (distAt x y i)) := by
  have hh := (h i).add (g i)
  rw [zero_add] at hh
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hh
  rw [Real.dist_eq,abs_le]
  have h₁ := triangleAt (hu n) hx (hv n) i
  have h₂ := triangleAt hx hy (hv n) i
  have h₃ := triangleAt hx (hu n) hy i
  have h₄ := triangleAt (hu n) (hv n) hy i
  rw [at_symm y] at h₂
  rw [at_symm x (u n)] at h₃
  exact ⟨by linarith,by linarith⟩

lemma gap_cont (hu : ∀ n, Cube (u n)) (hv : ∀ n, Cube (v n)) (hx : Cube x) (hy : Cube y)
    (h : Approaches u x) (g : Approaches v y) :
    Tendsto (fun n => gap (u n) (v n)) atTop (𝓝 (gap x y)) := by
  refine (dist_limit hu hv hx hy h g 0).add ?_
  apply tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_right (1+1))
  · intro i; exact (dist_limit hu hv hx hy h g (i+1)).const_mul _
  refine Eventually.of_forall fun n i => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (dist_ge ..))]
  exact mul_le_mul_of_nonneg_left (dist_bound (hu n) (hv n) _) (by positivity)

lemma finite_motion (h : W.small d) (x : Record) (i : ℕ) :
    distAt (x.mapped W).box x.box i ≤ 2*(degree i:ℝ)^4*d := by
  rw [(x.mapped W).distance]
  simp only [Record.mapped,Record.read,moved_moment]
  exact displacement _ (schedule W.flip) h.flip x.mark (levels_of_ordered x.grid) _

theorem time_estimate (h : W.small d) (hx : x ∈ domain) (i : ℕ) :
    distAt (transport W x) x i ≤ 2*(degree i:ℝ)^4*d := by
  obtain ⟨u,hu⟩ := hx.2.2
  exact le_of_tendsto (dist_limit (fun _ => Record.cube _) (fun _ => Record.cube _)
    (moved_cube _ hx.1) hx.1 (moved_limit W hx.1 hu) hu i)
    (Eventually.of_forall fun _ => finite_motion h _ i)

def motionCoeff (i : ℕ) := (1/4:ℝ)^i * (2*(degree (i+1):ℝ)^4)
def motionCost := 2*(degree 0:ℝ)^4 + ∑' i, motionCoeff i

lemma motion_sum : Summable motionCoeff := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 4
    (by norm_num : ‖(1/4:ℝ)‖ < 1)
  apply (((summable_nat_add_iff 2).mpr h).mul_left 512).congr
  intro i
  simp [motionCoeff,degree,pow_add]
  ring

theorem time_modulus : ShiftEst domain transport motionCost := by
  intro W d hd x hx
  rw [motionCost,add_mul,←tsum_mul_right]
  refine add_le_add (time_estimate hd hx 0) ((high_sum (moved_cube _ hx.1) hx.1).tsum_le_tsum
    ?_ (motion_sum.mul_right d))
  intro i
  rw [motionCoeff,mul_assoc]
  exact mul_le_mul_of_nonneg_left (time_estimate hd hx (i+1)) (by positivity)


end
end OddSpin.Layer
