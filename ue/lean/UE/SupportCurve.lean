module
public import UE.Branch
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
namespace UE
open Real Set
noncomputable section

variable {k d : ℕ} {a p u y : ℝ}

/-- The slope at the positive fixed point lies strictly below one. -/
theorem support_slope (hk : 3 ≤ k) (hy : UpperBranch k y) :
    (k-1:ℝ)*y*exp (-y)/survival y ∈ Set.Ico (0:ℝ) 1 := by
  have hp := (surv hy.pos).1
  have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hy' := hy.pos
  refine ⟨by have := sub_pos.mpr hk'; positivity, (div_lt_one hp).mpr ?_⟩
  have hs := mul_lt_mul_of_pos_right (branch_sign hy) (exp_pos (-y))
  rw [sub_mul (exp y),← exp_add,add_neg_cancel,exp_zero,one_mul] at hs
  exact hs

/-- If a positive derivative is log concave, a tangent point that beats the
origin for the tilted function beats every point of the positive half line. -/
theorem support_mvt {f g : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (g x - g p) x)
    (hg : ∀ x : ℝ, 0 < x → 0 < g x)
    (hc : ConcaveOn ℝ (Ioi 0) (fun x => log (g x)))
    (hp : 0 < p) (h0 : f 0 < f p) (hu : 0 ≤ u) : f u ≤ f p := by
  have step {b c : ℝ} (h : b < c) :=
    exists_hasDerivAt_eq_slope f (fun x => g x - g p) h
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have up {b c : ℝ} (h : b < c) (hf : f b < f c) :
      ∃ x ∈ Ioo b c, g p < g x := by
    obtain ⟨x,hx,he⟩ := step h
    exact ⟨x,hx,sub_pos.mp (he.symm ▸ div_pos (sub_pos.mpr hf) (sub_pos.mpr h))⟩
  have fall {x z w : ℝ} (hx : 0 < x) (hz : x < z) (hw : z < w)
      (hzx : g z < g x) : g w < g z := by
    have hz' := hx.trans hz
    have hw' := hz'.trans hw
    apply (log_lt_log_iff (hg w hw') (hg z hz')).mp
    exact hc.lt_right_of_left_lt hx hw'
      (by rw [openSegment_eq_Ioo (hz.trans hw)]; exact ⟨hz,hw⟩)
      (log_lt_log (hg z hz') hzx)
  by_contra! h
  rcases lt_trichotomy u p with hl | rfl | hr
  · have hu' : 0 < u := hu.lt_of_ne (by rintro rfl; exact (h0.trans h).false)
    obtain ⟨x,hx,hgx⟩ := up hu' (h0.trans h)
    obtain ⟨z,hz,he⟩ := step hl
    have hgz : g z < g p := by
      apply sub_neg.mp
      rw [he]
      exact div_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr hl)
    exact (fall hx.1 (hx.2.trans hz.1) hz.2 (hgz.trans hgx)).asymm hgz
  · exact h.false
  · obtain ⟨x,hx,hgx⟩ := up hp h0
    obtain ⟨w,hw,hgw⟩ := up hr h
    exact (fall hx.1 hx.2 hw.1 hgx).asymm hgw

theorem support_exp (hd : 0 < d) (ha : 0 < a) (hp : 0 < p)
    (he : 1 - exp (-a*p^d) = p)
    (hs : a*d*p^(d-1)*exp (-a*p^d) < 1) (hu : 0 ≤ u) :
    1 - exp (-a*u^d) ≤ p + a*d*p^(d-1)*exp (-a*p^d)*(u-p) := by
  let g (x : ℝ) := a*d*x^(d-1)*exp (-a*x^d)
  let f (x : ℝ) := 1 - exp (-a*x^d) - g p*x
  have hder (x : ℝ) : HasDerivAt f (g x - g p) x := by
    have h := ((((hasDerivAt_id' x).fun_pow d).const_mul (-a)).exp.const_sub 1).fun_sub
      ((hasDerivAt_id' x).const_mul (g p))
    convert h using 1
    unfold g
    ring
  have hg (x : ℝ) (hx : 0 < x) : 0 < g x := by unfold g; positivity
  have hc : ConcaveOn ℝ (Ioi 0) (fun x => log (g x)) := by
    have hl := strictConcaveOn_log_Ioi.concaveOn.smul
      (show 0 ≤ ((d-1:ℕ):ℝ) by positivity)
    have hm := (((convexOn_pow (𝕜 := ℝ) d).subset Ioi_subset_Ici_self
      (convex_Ioi _)).smul ha.le)
    refine ((hl.sub hm).add_const (log (a*d))).congr ?_
    intro x hx
    have hx' : 0 < x := hx
    simp only [Pi.add_apply,Pi.sub_apply,smul_eq_mul,g]
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp,
      log_mul (x := a*d) (by positivity) (by positivity), log_pow]
    ring
  have h0 : f 0 < f p := by
    simp only [f,zero_pow hd.ne',mul_zero,exp_zero,he]
    have h : g p < 1 := hs
    linarith only [mul_lt_mul_of_pos_right h hp]
  have h := support_mvt hder hg hc hp h0 hu
  simp only [f,g,he] at h
  linarith only [h]

/-- The tangent at the positive fixed point supports the whole recursion. -/
theorem support_curve (hk : 3 ≤ k) (hy : UpperBranch k y) (hu : 0 ≤ u) :
    1 - exp (-(k:ℝ)*density k y*u^(k-1)) ≤ survival y +
      ((k-1:ℝ)*y*exp (-y)/survival y)*(u-survival y) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hp := (surv hy.pos).1
  have ha : 0 < (k:ℝ)*density k y := by unfold density; have := hy.pos; positivity
  have ha' : -((k:ℝ)*density k y)*survival y^(k-1) = -y := by
    unfold density
    field_simp
  have hs : (k:ℝ)*density k y*((k-1:ℕ):ℝ)*survival y^(k-1-1)*
      exp (-((k:ℝ)*density k y)*survival y^(k-1)) = (k-1:ℝ)*y*exp (-y)/survival y := by
    rw [ha',Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one]
    unfold density
    field_simp
    rw [mul_assoc _ (survival y ^ _) _, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ k-1 by omega)]
    ring
  rw [neg_mul,← hs]
  apply support_exp (by omega) ha hp _ _ hu
  · rw [ha']; rfl
  · rw [hs]; exact (support_slope hk hy).2

end
end UE
