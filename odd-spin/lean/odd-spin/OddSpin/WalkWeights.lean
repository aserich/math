module
public import OddSpin.SignWalk

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Heat
noncomputable section
open Real Set OneStep


/-! # Lower bounds for both log moments at the same translate -/
variable {a b c h t : ℝ} {l : Leaf} {m : Coeff}

lemma log_distance (ha : 0<a) (hb : a ≤ b) (hc : a ≤ c) :
    |log b - log c| *a ≤ |b-c| := by
  wlog h : c ≤ b generalizing b c
  · rw [abs_sub_comm,abs_sub_comm b]
    exact this hc hb (le_of_not_ge h)
  have hc' := ha.trans_le hc
  have hb' := ha.trans_le hb
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hc' h)),abs_of_nonneg (sub_nonneg.mpr h)]
  have hv := log_le_sub_one_of_pos (div_pos hb' hc')
  rw [log_div hb'.ne' hc'.ne',←div_self hc'.ne',←sub_div] at hv
  exact (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr (log_le_log hc' h))).trans
    ((le_div_iff₀ hc').mp hv)

lemma tangent_lower (l : Leaf) (x y : ℝ) : l.u x * (y-x) ≤ l.F y - l.F x := by
  by_cases he : x=y
  · simp [he]
  obtain ⟨z,hz,h⟩ := slope_witness l.F l.u he (fun z _ => l.dF z)
  rw [slope_def_field,eq_div_iff (sub_ne_zero.mpr (Ne.symm he))] at h
  rw [←h]
  have hm : Monotone l.u := monotone_of_hasDerivAt_nonneg l.du l.bp
  rcases mem_uIcc.mp hz with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact mul_le_mul_of_nonneg_right (hm h₁) (sub_nonneg.mpr (h₁.trans h₂))
  exact mul_le_mul_of_nonpos_right (hm h₂) (sub_nonpos.mpr (h₁.trans h₂))

lemma wt_lower (l : Leaf) (m : Coeff) (x z : ℝ) :
    l.wt m x + l.wt m x*(m*l.u x)*z ≤ l.wt m (x+z) := by
  have hi := tangent_lower l x (x+z)
  rw [add_sub_cancel_left] at hi
  have h := (add_one_le_exp (m*(l.u x*z))).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hi m.property.1))
  have hm := mul_le_mul_of_nonneg_left h (l.wt_pos m x).le
  simp only [Leaf.wt,←exp_add,show m*l.F x+m*(l.F (x+z)-l.F x) = m*l.F (x+z) by ring] at hm
  unfold Leaf.wt
  linarith

lemma hwt_lower (l : Leaf) (m : Coeff) (t x : ℝ) : l.wt m x ≤ H t (l.wt m) x := by
  have h₁ : (∫ z : ℝ, z ∂normal 1) = 0 := by
    simpa using stein (eg_const 1) (eg_const 0) (fun z => hasDerivAt_const z 1)
  have h := wt_lower l m x
  unfold H
  let b := l.wt m x*(m*l.u x)*√t
  have i₀ := integrable_const (μ:=normal 1) (l.wt m x)
  have i₁ := (eg_id.int 1).const_mul b
  have he : (∫ z, l.wt m x + b*z ∂normal 1) = l.wt m x := by
    rw [integral_add i₀ i₁,integral_const_mul,h₁]; simp
  exact he.symm.trans_le (integral_mono (i₀.add i₁) (((l.egwt m).affine x (√t)).int 1)
    (fun z => by simpa only [b,mul_assoc] using h (√t*z)))

lemma wwt_lower (l : Leaf) (m : Coeff) (h : ℝ) (n : ℕ) (x : ℝ) :
    l.wt m x ≤ walk h (l.wt m) n x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [walk,toss]
    linarith [(wt_lower l m x h).trans (ih _),(wt_lower l m x (-h)).trans (ih _)]

lemma weight_shift (l : Leaf) (m : Coeff) (x y : ℝ) :
    l.wt m (x+y) ≤ l.wt m x*(2*cosh y) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_abs_cosh y) (l.wt_pos m x).le)
  rw [Leaf.wt,Leaf.wt,←exp_add,exp_le_exp]
  have h := (le_abs_self _).trans (l.lip (x+y) x)
  rw [add_sub_cancel_left] at h
  linarith [(mul_le_mul_of_nonneg_left h m.property.1).trans
    (mul_le_of_le_one_left (abs_nonneg _) m.property.2)]


end
end OddSpin.Heat
