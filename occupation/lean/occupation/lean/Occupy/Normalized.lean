module
public import Occupy.ConditionalPGF
public import Occupy.ConditionalMean

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {L h : ℕ} {e : Wire A}
open scoped Classical

def normalized (h : ℕ) (A : Batch r s d) (e : Wire A) := Z A e / av (avoid h A) (Z A)

def likelihood (d k h L : ℕ) (x : Fin L → ℕ) :=
  exp (-(∑ i, signal k (h+i.val+1) * means d k h L i)) *
    ∏ i, (1+signal k (h+i.val+1)) ^ x i

theorem likelihood_eq (he : e ∈ avoid h A) (L : ℕ) :
    likelihood d (r+s) h L (counts h L e) =
      exp (drift d (r+s) h) * predictor (h+L) A e := by
  rw [likelihood,predictor,group_cycles ((mem_filter.mp he).2),← mul_assoc,← exp_add]
  congr 2
  unfold drift activity means
  rw [sum_range_add,sum_range (n:=L)]
  ring

theorem normalized_eq (h : ℕ) (A : Batch r s d) (e : Wire A) :
    normalized h A e = Y A e / tiltMass h A := by
  unfold tiltMass Y
  rw [av_div,div_div_div_cancel_right₀ (firstZ_pos A).ne']
  rfl

theorem normalized_scale (ha : 0 < tiltMass h A) (c : ℝ) :
    av (avoid h A) (fun e => |normalized h A e - c * Y A e|) = |1-c*tiltMass h A| := by
  let m := tiltMass h A
  have he (e) : |normalized h A e - c * Y A e| = |m⁻¹-c| * Y A e := by
    rw [normalized_eq,div_eq_inv_mul,← sub_mul,abs_mul,abs_of_nonneg (Y_nonneg A e)]
  rw [av_congr (fun e _ => he e),mul_av]
  change |m⁻¹-c| * m = |1-c*m|
  rw [← abs_of_pos (show 0 < m from ha),← abs_mul,abs_of_pos (show 0 < m from ha),
    sub_mul,inv_mul_cancel₀ ha.ne']

theorem normalized_distance (ha : 0 < tiltMass h A) (hS : (avoid h A).Nonempty) (L : ℕ) :
    av (avoid h A) (fun e => |normalized h A e - likelihood d (r+s) h L (counts h L e)|) ≤
      |1-exp (drift d (r+s) h)*tiltMass h A| +
      exp (drift d (r+s) h) * √(gapSq (h+L) A / prob univ (fun e => e ∈ avoid h A)) := by
  let S := avoid h A
  let c := exp (drift d (r+s) h)
  let g (e : Wire A) := Y A e - predictor (h+L) A e
  have hc : 0 < c := exp_pos _
  have hx := (av_root hS g).trans (sqrt_le_sqrt (av_restrict S (f:=fun e => (g e)^2)
    (fun _ => sq_nonneg _)))
  refine le_trans ?_ (add_le_add (normalized_scale ha c).le (mul_le_mul_of_nonneg_left hx hc.le))
  rw [← mul_av,← av_add]
  apply av_mono
  intro e he
  rw [likelihood_eq he]
  have hh := abs_sub_le (normalized h A e) (c * Y A e) (c * predictor (h+L) A e)
  rw [← mul_sub,abs_mul,abs_of_pos hc] at hh
  exact hh
end
end Occupy
