module

public import OddSpin.Terminal

@[expose] public section
open MeasureTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section
open OneStep

/-! # Matching the two transition laws at the variance cut -/

def reference (m : Coeff) (v t : ℝ) := if t < v then m.val else 1

def pre (m : Coeff) (v : ℝ) : Window :=
  ⟨0,v,m,terminal,fun _ => 1,eg_const _,fun _ => one_pos⟩

def post (m : Coeff) (v c : ℝ) : Window :=
  ⟨v,c,full,terminal,tiltWeight (m.val-1),tilt_eg _,tiltWeight_pos _⟩

variable (m : Coeff) (v c t : ℝ)

lemma ref_left : Flat (reference m v) 0 v m :=
  fun _ ht => ite_eq_left ht.2

lemma ref_right : Flat (reference m v) v c full :=
  fun _ ht => ite_eq_right (not_lt.mpr ht.1.le)

lemma stair_ref : Stair (reference m v) := by
  refine ⟨⟨Measurable.ite measurableSet_Iio measurable_const measurable_const,fun t => ?_⟩,
    {v},finite_singleton _,fun a b _ hd => ?_⟩
  · unfold reference; split
    · exact m.property
    exact ⟨zero_le_one,le_rfl⟩
  rcases le_or_gt b v with h|h
  · exact ⟨m,fun t ht => ite_eq_left (ht.2.trans_le h)⟩
  have ha : v ≤ a := le_of_not_gt (fun ha => disjoint_singleton_right.mp hd ⟨ha,h⟩)
  exact ⟨full,fun t ht => ite_eq_right (not_lt.mpr (ha.trans ht.1.le))⟩

def curve (t : ℝ) : Leaf :=
  if t < v then (terminal.path full c v).path m v t else terminal.path full c t

lemma ref_run : Run (reference m v) (curve m v c) 0 c :=
  (Run.of_flat m (terminal.path full c v) (ref_left m v)).join
    (Run.of_flat full terminal (ref_right m v c)) (Leaf.path_end _ _ _)

lemma ref_low {t : ℝ} (ht : t ≤ v) (hv : v ≤ c) :
    curve m v c t = ((pre m v).P t).shift ((c-v)/2) := by
  unfold curve
  have he : terminal.path full c v = terminal.shift ((c-v)/2) := end_step (sub_nonneg.mpr hv)
  rcases ht.eq_or_lt with rfl|h
  · simp [pre,Window.P,he]
  rw [ite_eq_left h,he,Leaf.path,Leaf.shift_step]
  rfl

lemma ref_high {t : ℝ} (ht : v ≤ t) :
    curve m v c t = (post m v c).P t := ite_eq_right (not_lt.mpr ht)

lemma ref_end (hv : v ≤ c) : curve m v c c = terminal := by
  rw [ref_high _ _ _ hv]; exact Leaf.path_end _ _ _

lemma ref_value (hv : 0 ≤ v) (hc : v ≤ c) :
    stepSite c (reference m v) = terminal.value m v 0 + (c-v)/2 := by
  obtain ⟨hu,he⟩ := solved (stair_ref m v) (hv.trans hc)
  have h := hu.value_le (stair_ref m v).toProfile (stair_ref m v).toProfile
    (ref_run m v c) (hv.trans hc) (he.trans (ref_end m v c hc).symm) 0
  rw [ref_low _ _ _ hv hc] at h
  simpa [stepSite,dist₁,pre,Window.P,Leaf.shift,Leaf.path,Leaf.step,sub_eq_zero] using h

lemma pre_Z : (pre m v).Z = norm m v := by
  rw [Window.Z,Window.raw_start]
  simp [pre,Window.w,Window.P,Leaf.path,Leaf.wt_step,norm,Leaf.k0]

lemma pre_E (f : ℝ → ℝ) :
    (pre m v).E t f =
    H t (fun z => terminal.k0 m (v-t) z * f z) 0 / norm m v := by
  rw [Window.E,pre_Z]
  simp [Window.raw,pre,Window.w,Window.P,Leaf.path,Leaf.wt_step,Leaf.k0]

lemma pre_at_zero (f : ℝ → ℝ) : (pre m v).E 0 f = f 0 := by
  rw [pre_E,H_zero,sub_zero]
  exact mul_div_cancel_left₀ _ (norm_pos _ _).ne'

lemma pre_end (f : ℝ → ℝ) :
    (pre m v).E v f = H v (fun z => tiltWeight m z*f z) 0/norm m v := by
  simp [pre_E,Leaf.k0,terminal_wt]

lemma post_P {t : ℝ} (ht : t ≤ c) : (post m v c).P t = terminal.shift ((c-t)/2) :=
  end_step (sub_nonneg.mpr ht)

lemma post_w {t : ℝ} (ht : t ≤ c) :
    (post m v c).w t = fun z => exp ((c-t)/2)*cosh z := by
  unfold Window.w
  rw [post_P _ _ _ ht]
  ext z
  change exp (1 * (log (cosh z)+(c-t)/2)) = _
  rw [one_mul,exp_add,exp_log (cosh_pos _),mul_comm]

lemma shift_weight (m z : ℝ) :
    tiltWeight (m-1) z * cosh z = tiltWeight m z := by
  unfold tiltWeight
  rw [← Real.rpow_add_one (cosh_pos _).ne',sub_add_cancel]

lemma post_Z (hv : v ≤ c) : (post m v c).Z = exp ((c-v)/2)*norm m v := by
  rw [Window.Z,Window.raw_start]
  change H v (fun z => tiltWeight (m.val-1) z * (post m v c).w v z) 0 = _
  rw [post_w _ _ _ hv,norm,Leaf.k0,terminal_wt,← H_mul]
  congr 1
  ext z
  rw [mul_left_comm,shift_weight]

lemma post_E {t : ℝ} (ht : t ≤ c) (hv : v ≤ c) (f : ℝ → ℝ) :
    (post m v c).E t f = exp ((v-t)/2) *
      H v (fun z => tiltWeight (m.val-1) z * H (t-v) (fun u => cosh u*f u) z) 0 /
        norm m v := by
  rw [Window.E,post_Z _ _ _ hv,post_w _ _ _ ht]
  simp only [mul_assoc]
  rw [Window.raw_scale,show (c-t)/2 = (v-t)/2+(c-v)/2 by ring,exp_add]
  change exp _ * exp _ * H v _ 0 / _ = _
  have := norm_pos m.val v
  field_simp; rfl

lemma post_start (hv : v ≤ c) (f : ℝ → ℝ) :
    (post m v c).E v f = (pre m v).E v f := by
  rw [post_E _ _ _ hv hv,pre_end]
  simp only [sub_self,zero_div,exp_zero,one_mul,H_zero,← mul_assoc,shift_weight]

end
end OddSpin.Heat
