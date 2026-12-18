module
public import Selection.EntropyLimit

/-! Retaining every failure in a Poisson list of Bernoulli proposals. -/
@[expose] public section
open Real Selection Finset Filter Topology
noncomputable section
namespace Sparse.Proposals
variable {S : Type} {L : Rate S} {b n : ℝ} {v : S → ℝ}

/-- n times the successful reference intensity gives the proposal intensity.
The true success probability at coordinate i is v_i/n. -/
def reject (n : ℝ) (v : S → ℝ) (i : S) := (n - v i) / (n - 1)
def failures (n : ℝ) (L : Rate S) : Rate S := (n-1) • push L (reject n)

theorem failure_ratio (hn : 1 < n) (x : ℝ) :
    (1 - x/n) / (1 - 1/n) = (n - x) / (n - 1) := by
  have ht : 0 < n := by linarith
  rw (occs:=.pos [1,2]) [← div_self ht.ne']
  rw [← sub_div,← sub_div,div_div_div_cancel_right₀ ht.ne']

theorem reject_ct (n : ℝ) : Continuous (reject (S:=S) n) :=
  continuous_pi fun i => (continuous_const.sub (continuous_apply i)).div_const _

theorem reject_range (hn : 2 ≤ n) (ht : b < n) (hv : v ∈ box S 0 b) :
    reject n v ∈ box S 0 2 := by
  have hh : 0 < n-1 := by linarith
  intro i
  exact ⟨(div_pos (sub_pos.mpr ((hv i).2.trans_lt ht)) hh).le,
    (div_le_iff₀ hh).mpr (by linarith [(hv i).1])⟩

theorem failures_valid (hl : Valid L b) (hn : 2 ≤ n) (ht : b < n) :
    Valid (failures n L) 2 := by
  have h : Valid (push L (reject n)) 2 :=
    ⟨hl.push_map (reject_ct n),by norm_num,Supports.push_map hl.supp (reject_ct n)
      (fun _ hv => reject_range hn ht hv)⟩
  exact h.scale (by linarith : 0 ≤ n - 1)

theorem cancellation (hl : Regular L) (hn : 1 < n) :
    drift (L + failures n L) = 1 := by
  have hn' : 0 < n - 1 := by linarith
  funext i
  change exp ((L+failures n L) (fun w => 1-w i)) = 1
  have hc : Continuous (fun w : S → ℝ => 1 - reject n w i) :=
    continuous_const.sub ((continuous_apply i).comp (reject_ct n))
  simp only [Pi.add_apply,failures,Pi.smul_apply,smul_eq_mul,push]
  rw [← hl.left _ hc,← hl.add (f := fun w => 1-w i) (g := fun w => (n-1)*(1-reject n w i)) (continuous_const.sub (continuous_apply i)) (continuous_const.mul hc)]
  have he : (fun w : S → ℝ => 1 - w i + (n-1)*(1-reject n w i)) = (fun _ => 0) := by
    funext w
    unfold reject
    field_simp
    ring
  rw [he,hl.const,zero_mul,exp_zero]

theorem phi_le_square {x : ℝ} (hx : 0 ≤ x) : phi x ≤ (x - 1)^2 := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; norm_num [phi]
  unfold phi
  nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h) hx]

variable [Fintype S]
theorem reject_gain (hl : Valid L b) (hn : 2 ≤ n) (ht : b < n)
    (p : Selection.Dist S) :
    gain (failures n L) p ≤ b^2 * mass L / (n - 1) := by
  have hd : 0 < n - 1 := by linarith
  have hu : ∀ w ∈ box S 0 b, ridge (reject n w) p ≤ (b / (n-1))^2 := by
    intro w hw
    apply (phi_le_square (p.nonneg (box_nn (reject_range hn ht hw)))).trans
    have hc : p.E (reject n w) = (n - p.E w) / (n - 1) := by
      unfold reject
      conv_rhs => lhs; rw [← p.const n]
      simp only [Selection.Dist.E,← mul_div_assoc,← sum_div,mul_sub,sum_sub_distrib]
    rw [hc,sq_le_sq,abs_of_nonneg (div_nonneg hl.nn hd.le)]
    obtain ⟨ha,hb⟩ := p.bounds hw
    rw [abs_le]
    constructor <;> field_simp <;> linarith [hl.ge]
  have h : L (fun w => ridge (reject n w) p) ≤ L (fun _ => (b/(n-1))^2) :=
    Supports.le hl.supp hl.toRules ((ridge_v p).comp (reject_ct n)) continuous_const hu
  rw [hl.const] at h
  change (n-1) * L (fun w => ridge (reject n w) p) ≤ _
  apply (mul_le_mul_of_nonneg_left h hd.le).trans_eq
  field_simp

theorem failure_cost (hl : Valid L b) (hn : 2 ≤ n) (ht : b < n)
    (p : Selection.Dist S) :
    |cost p (L + failures n L) - cost p L| ≤ b^2 * mass L / (n - 1) := by
  have hf := failures_valid hl hn ht
  rw [abs_of_nonneg (sub_nonneg.mpr (hl.cost_mono hf p))]
  exact (hl.cost_add_bounds hf p).2.trans ((av_mono _ hf.gain_ct continuous_const
    (reject_gain hl hn ht)).trans_eq (av_const _ _))
end Sparse.Proposals
