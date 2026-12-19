module

public import OddSpin.Switch
public import OddSpin.Stability

@[expose] public section
open MeasureTheory ProbabilityTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section
open OneStep

/-! # The feedback identity, including the join of the two intervals -/

lemma expected_odd {f : ℝ → ℝ} (h : Continuous f) (ho : ∀ x, f (-x) = -f x) (v : ℝ) :
    H v f 0 = 0 := by
  let F := fun x => f (0+√v*x)
  have hF : Continuous F := by unfold F; fun_prop
  have he : (normal 1).map (fun x => -x) = normal 1 := by
    rw [normal,gaussianReal_map_neg,neg_zero]
  have h₁ : (∫ x, F (-x) ∂normal 1) = ∫ x, F x ∂normal 1 := by
    rw [← integral_map_of_stronglyMeasurable (by fun_prop) hF.stronglyMeasurable,he]
  have h₂ : (fun x => F (-x)) = fun x => -F x := by
    ext x; simp [F,ho]
  rw [h₂,integral_neg] at h₁
  change (∫ x, F x ∂normal 1) = 0
  linarith

variable (m : Coeff) {v c t : ℝ}

lemma gain_center (v : ℝ) : terminal.gain m v 0 = 0 := by
  rw [Leaf.gain,Leaf.k1,expected_odd (terminal.eg1 _).cont,zero_div]
  intro z
  simp only [Leaf.first,Leaf.wt,cosh_neg,terminal,tanh_neg,mul_neg]

lemma gamma_cont (v : ℝ) : Continuous (gamma m v) :=
  continuous_gamma continuous_const continuous_const continuous_id

lemma curv_cont (v : ℝ) : Continuous (curvature m v) :=
  continuous_curvature continuous_const continuous_const continuous_id

lemma gamma_zero (hv : 0 ≤ v) : gamma m v 0 = 0 := by
  rw [gamma_left m v hv,Window.Γ,pre_at_zero]
  change terminal.gain m (v-0) 0 ^ 2 = 0
  rw [gain_center]; norm_num

lemma gamma_cut (hv : 0 ≤ v) : gamma m v v = gaussianMoment m v 1 := by
  rw [gamma_left _ _ le_rfl,Window.Γ,pre_end]
  have he : (pre m v).P v = terminal := Leaf.path_end _ _ _
  rw [he,norm_eq hv,H_eq hv ((tilt_eg _).mul (terminal.egu.pow 2)).cont]
  simp [gaussianMoment,terminal]

lemma curv_cut (hv : 0 ≤ v) : curvature m v v = atMoment m v := by
  rw [curvature_left _ _ le_rfl,Window.Γ',pre_end]
  have he : (pre m v).P v = terminal := Leaf.path_end _ _ _
  rw [he,norm_eq hv,H_eq hv ((tilt_eg _).mul (terminal.egv.pow 2)).cont]
  have h (z : ℝ) : terminal.v z ^ 2 = (cosh z)⁻¹ ^ 4 := by
    rw [sech_tanh]; change (1-tanh z^2)^2 = _; ring
  simp only [zero_add,h,atMoment]

lemma gamma_abs (_hv : 0 ≤ v) (ht : 0 ≤ t) : |gamma m v t| ≤ 1 := by
  rcases le_total t v with h|h
  · rw [gamma_left m v h]
    exact (pre m v).Γ_bound ⟨ht,h⟩
  · rw [gamma_right m v t h le_rfl]
    exact (post m v t).Γ_bound ⟨h,le_rfl⟩

lemma curv_abs (ht : 0 ≤ t) : |curvature m v t| ≤ 1 := by
  rcases le_total t v with h|h
  · rw [curvature_left m v h]
    exact (pre m v).Γ'_bound ⟨ht,h⟩
  · rw [curvature_right m v t h le_rfl]
    exact (post m v t).Γ'_bound ⟨h,le_rfl⟩

lemma Window.primitive (W : Window) {r s : ℝ} (hr : W.a ≤ r) (hrs : r ≤ s) (hs : s ≤ W.b) :
    (∫ t in r..s, W.Γ' t) = W.Γ s - W.Γ r :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrs W.Γ_cont.continuousOn
    (fun _ h => W.overlap (Ioo_subset_Ioo hr hs h)) (W.Γ'_cont.intervalIntegrable _ _)

lemma gamma_primitive (hv : 0 ≤ v) (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, curvature m v s) = gamma m v t := by
  have h₀ : (pre m v).Γ 0 = 0 := (gamma_left m v hv).symm.trans (gamma_zero m hv)
  have h₁ (s : ℝ) (hs : s ∈ Icc (0:ℝ) v) :
      (∫ z in (0:ℝ)..s, curvature m v z) = gamma m v s := by
    rw [eq_integral (g:=(pre m v).Γ') hs.1 (fun z hz => curvature_left _ _ (hz.2.le.trans hs.2)),
      (pre m v).primitive (r:=0) le_rfl hs.1 hs.2,h₀,sub_zero,gamma_left m v hs.2]
  rcases le_total t v with h|h
  · exact h₁ t ⟨ht,h⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals ((curv_cont m v).intervalIntegrable 0 v)
    ((curv_cont m v).intervalIntegrable v t),h₁ v ⟨hv,le_rfl⟩,
    eq_integral (g:=(post m v t).Γ') h (fun z hz => curvature_right _ _ _ hz.1.le hz.2.le),
    (post m v t).primitive (r:=v) le_rfl h le_rfl,gamma_right m v t (t:=v) le_rfl h,
    gamma_right m v t h le_rfl]
  ring

theorem gamma_deriv (hv : 0 ≤ v) (ht : 0 < t) :
    HasDerivAt (gamma m v) (curvature m v t) t :=
  (continuous_primitive (curv_cont m v) 0 t).congr_of_eventuallyEq
    ((eventually_gt_nhds ht).mono fun _ h => (gamma_primitive m hv h.le).symm)

lemma gamma_le (hv : 0 ≤ v) (ht : 0 ≤ t) : gamma m v t ≤ t := by
  rw [← gamma_primitive m hv ht]
  simpa using intervalIntegral.integral_mono_on (μ:=volume) ht ((curv_cont m v).intervalIntegrable _ _)
    (intervalIntegrable_const (c:=(1:ℝ))) (fun _ h => (le_abs_self _).trans (curv_abs (v:=v) m h.1))

end
end OddSpin.Heat
