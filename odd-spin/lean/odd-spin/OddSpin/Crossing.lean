module

public import OddSpin.ShockSlope

@[expose] public section
open MeasureTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-! # Existence of a simple replica-symmetric root -/

variable {f g : ℝ → ℝ} {a b d : ℝ}

lemma rise (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (hp : ∀ x ∈ Ioo a b, 0 < g x) : f a < f b := by
  obtain ⟨x,hx,hg⟩ := exists_hasDerivAt_eq_slope f g hab hf h
  have hi := hp x hx
  rw [hg] at hi
  rw [lt_div_iff₀ (sub_pos.mpr hab),zero_mul] at hi
  exact sub_pos.mp hi

lemma fall (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (hp : ∀ x ∈ Ioo a b, g x < 0) : f b < f a := by
  simpa using rise hab hf.neg (g:= fun x => -g x)
    (fun x hx => (h x hx).neg) (fun x hx => neg_pos.mpr (hp x hx))

structure Cross (f : ℝ → ℝ) (a : ℝ) : Prop where
  pos : 0 < a
  zero : f a = 0
  neg : ∀ t ∈ Ioo (0:ℝ) a, f t < 0
  above : ∀ t, a < t → 0 < f t

theorem cross_of_deriv (hf : Continuous f) (h : ∀ x > 0, HasDerivAt f (g x) x)
    (hz : f 0 = 0) (hb : ∃ b > 0, 0 < f b) (ha : 0 < a)
    (hn : ∀ x ∈ Ioo (0:ℝ) a, g x < 0) (hp : ∀ x, a < x → 0 < g x) :
    ∃ v, a < v ∧ Cross f v := by
  have h₁ (x : ℝ) (hx : x ∈ Ioc (0:ℝ) a) : f x < 0 := by
    rw [← hz]
    exact fall hx.1 hf.continuousOn (g:=g) (fun y hy => h _ hy.1)
      (fun y hy => hn y (Ioo_subset_Ioo le_rfl hx.2 hy))
  have h₂ {x y : ℝ} (hx : a ≤ x) (hy : x < y) : f x < f y :=
    rise hy hf.continuousOn (g:=g) (fun _ ht => h _ ((ha.trans_le hx).trans ht.1))
      (fun _ ht => hp _ (hx.trans_lt ht.1))
  obtain ⟨b,hb,hf'⟩ := hb
  have hab : a < b := lt_of_not_ge fun hn => (h₁ _ ⟨hb,hn⟩).not_ge hf'.le
  obtain ⟨v,hv,he⟩ := intermediate_value_Ioo hab.le hf.continuousOn
    (show 0 ∈ Ioo (f a) (f b) from ⟨h₁ _ ⟨ha,le_rfl⟩,hf'⟩)
  refine ⟨v,hv.1,ha.trans hv.1,he,fun t ht => ?_,fun t ht => ?_⟩
  · rcases le_total t a with hle|hle
    · exact h₁ t ⟨ht.1,hle⟩
    exact lt_of_lt_of_eq (h₂ hle ht.2) he
  exact he ▸ h₂ hv.1.le ht

variable (k : ℕ) {t : ℝ}

def num (t : ℝ) := Q t - (k:ℝ)*t*qd t
def area (t : ℝ) := (∫ z in (0:ℝ)..t, Q z) - (k:ℝ)/(k+1) * t*Q t

lemma num_deriv (ht : 0 < t) :
    HasDerivAt (num k) ((1 - k + (k:ℝ)*elasticity t)*qd t) t := by
  convert (Q_deriv ht).sub (((hasDerivAt_id' t).const_mul (k:ℝ)).mul (qd_deriv ht)) using 1
  · rfl
  field_simp
  ring

lemma num_cont : Continuous (num k) :=
  Q_cont.sub ((continuous_const.mul continuous_id).mul qd_cont)

lemma area_deriv (ht : 0 < t) :
    HasDerivAt (area k) (num k t / ((k:ℝ)+1)) t := by
  convert (continuous_primitive Q_cont 0 t).sub
    (((hasDerivAt_id' t).const_mul ((k:ℝ)/(k+1))).mul (Q_deriv ht)) using 1
  · rfl
  unfold num
  field_simp
  ring

lemma area_cont : Continuous (area k) :=
  (continuous_iff_continuousAt.mpr fun _ => (continuous_primitive Q_cont _ _).continuousAt).sub
    ((continuous_const.mul continuous_id).mul Q_cont)

lemma positive_area : ∃ b > 0, 0 < area k b := by
  let b := 3*((k:ℝ)+1)
  have hb : 0 < b := by unfold b; positivity
  let f := fun x => x+2*exp (-(x/2))
  have hd (x) : HasDerivAt f (1-exp (-(x/2))) x := by
    convert (hasDerivAt_id' x).add ((((hasDerivAt_id' x).div_const 2).neg.exp).const_mul 2) using 1
    simp; ring
  have hi : IntervalIntegrable (fun x : ℝ => 1-exp (-(x/2))) volume 0 b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h := intervalIntegral.integral_mono_on hb.le hi (Q_cont.intervalIntegrable 0 b)
    (fun x hx => Q_lower hx.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=f) (fun x _ => hd x) hi] at h
  have h₀ : f 0 = 2 := by simp [f]
  have h₁ : b < f b := lt_add_of_pos_right _ (by positivity)
  have h₂ : (k:ℝ)/(k+1)*b = 3*k := by unfold b; field_simp
  have h₃ := mul_le_mul_of_nonneg_left (Q_lt hb.le).le
    (show 0 ≤ (3:ℝ)*k by positivity)
  refine ⟨b,hb,?_⟩
  rw [area,h₂]
  linarith [show b = 3*((k:ℝ)+1) from rfl]

lemma num_positive : ∃ t > 0, 0 < num k t := by
  obtain ⟨b,hb,h⟩ := positive_area k
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope (area k) (fun t => num k t/((k:ℝ)+1))
    hb (area_cont _).continuousOn (fun _ hu => area_deriv _ hu.1)
  have he : area k 0 = 0 := by simp [area]
  simp only [he,sub_zero] at hd
  have hi := (div_pos h hb).trans_eq hd.symm
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < (k:ℝ)+1),zero_mul] at hi
  exact ⟨t,ht.1,hi⟩

variable {k}

theorem shock (hk : 2 ≤ k) : ∃ d v, Cross (num k) d ∧ d < v ∧ Cross (area k) v := by
  have hk' : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hkp : 0 < (k:ℝ) := by linarith
  obtain ⟨r,hr,he⟩ := intermediate_value_Ioo (show (0:ℝ) ≤ 4 by norm_num)
    elasticity_cont.continuousOn (show ((k:ℝ)-1)/k ∈ Ioo (elasticity 0) (elasticity 4) from by
      rw [elasticity_zero]
      refine ⟨div_pos (by linarith) hkp,?_⟩
      have hh := elasticity_lower 4
      exact (div_lt_one hkp |>.mpr (by linarith)).trans (by linarith))
  have h₀ := (eq_div_iff hkp.ne').mp he
  obtain ⟨d,_,hd⟩ := cross_of_deriv (num_cont k) (fun _ h => num_deriv k h)
    (by simp [num]) (num_positive k) hr.1
    (fun t ht => mul_neg_of_neg_of_pos (by
      linarith [mul_lt_mul_of_pos_left (elasticity_mono ht.1 hr.1 ht.2) hkp]) (qd_pos ht.1.le))
    (fun t ht => mul_pos (by
      linarith [mul_lt_mul_of_pos_left (elasticity_mono hr.1 (hr.1.trans ht) ht) hkp])
      (qd_pos (hr.1.trans ht).le))
  obtain ⟨v,hv,h⟩ := cross_of_deriv (area_cont k) (fun _ ht => area_deriv k ht)
    (by simp [area]) (positive_area k) hd.pos
    (fun t ht => div_neg_of_neg_of_pos (hd.neg t ht) (by positivity))
    (fun t ht => div_pos (hd.above t ht) (by positivity))
  exact ⟨d,v,hd,hv,h⟩

end
end OddSpin.Heat
