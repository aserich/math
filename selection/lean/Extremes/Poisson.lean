module
public import Extremes.Channel

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


variable {L : Rate Bool} {F f : (Bool → ℝ) → ℝ} {u : Bool → ℝ}

theorem steps_floor (l : Valid L b) (c : Continuous F)
    (n : ∀ v, 0 ≤ v → 0 ≤ F v) (cf : Continuous f)
    (mix : ∀ u v, 0 ≤ u → 0 ≤ v → f u * F v ≤ f (u*v))
    (hu : 0 ≤ u) (d : ℕ) :
    f u * L F ^ d ≤ steps L d f u := by
  have hn := l.supp c (fun v hv => n v (box_nn hv))
  induction d generalizing u with
  | zero => simp
  | succ d ih =>
    rw [steps_succ,pow_succ,← mul_assoc,← l.left _ c]
    apply Supports.le l.supp l.toRules (continuous_const.mul c)
      ((l.steps_ct d cf).comp (continuous_const.mul continuous_id))
    intro v hv
    have q := box_nn hv
    change f u * L F ^ d * F v ≤ steps L d f (u*v)
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (mix u v hu q) (pow_nonneg hn d)).trans
      (ih (mul_nonneg hu q))

theorem observe_floor (l : Valid L b) (c : Continuous F) (n : ∀ v, 0 ≤ v → 0 ≤ F v)
    (cf : Growth f) (mix : ∀ u v, 0 ≤ u → 0 ≤ v → f u * F v ≤ f (u*v))
    (hd : drift L = 1) (hu : 0 ≤ u) :
    f u * exp (L F - mass L) ≤ observe L f u := by
  have ha := ((exp_series (L F)).mul_left (f u))
  have he := ha.summable.tsum_le_tsum (g := series L f u)
    (fun d => by
      rw [series,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (steps_floor l c n cf.ct mix hu d) (by positivity))
    (l.series_sm cf u)
  rw [ha.tsum_eq] at he
  rw [observe,hd,mul_one,sub_eq_add_neg,exp_add,mul_comm (exp (L F)),mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (exp_pos _).le

theorem updated_floor (l : Valid L b) (c : Continuous F)
    (n : ∀ v, 0 ≤ v → 0 ≤ F v)
    {g : Dist Bool → ℝ} (cg : Continuous g)
    (mix : ∀ u v, 0 ≤ u → 0 ≤ v → weighted prior g u * F v ≤ weighted prior g (u*v))
    (hd : drift L = 1) :
    g prior * exp (L F - mass L) ≤ av (update prior L) g := by
  rw [l.update_test prior cg,← weighted_dist prior prior g]
  exact observe_floor l c n (growth_weighted _ cg) mix hd prior.nn

end
end Selection.Extremes
