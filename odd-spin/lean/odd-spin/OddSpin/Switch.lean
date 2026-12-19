module

public import OddSpin.OneCut

@[expose] public section
open MeasureTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section
open OneStep

/-! # Continuity in the position and mass of the variance cut -/

section
variable {Y : Type*} [TopologicalSpace Y] {m : Y → Coeff}

lemma family_weight {a : Y → ℝ} (ha : Continuous a) (hle : ∀ y, a y ≤ 1) :
    Family (fun y => tiltWeight (a y)) := by
  obtain ⟨A,hA,h⟩ := egcosh.growth
  refine family_cont ((continuous_cosh.comp continuous_snd).rpow
    (ha.comp continuous_fst) (fun z => Or.inl (cosh_pos _).ne')) fun y =>
    ⟨A,hA,Eventually.of_forall fun t z => ?_⟩
  rw [abs_of_pos (tiltWeight_pos _ _)]
  exact (rpow_le_rpow_of_exponent_le (one_le_cosh z) (hle t)).trans (by
    rw [rpow_one]; exact (le_abs_self _).trans (h _))

lemma family_0 (hm : Continuous m) :
    Family (fun y => terminal.wt (m y)) := by
  simp only [terminal_wt]
  exact family_weight hm.subtype_val (fun y => (m y).property.2)

lemma family_1 (hm : Continuous m) :
    Family (fun y => terminal.first (m y)) :=
  (family_0 hm).mul (Family.const terminal.egu)

lemma family_2 (hm : Continuous m) :
    Family (fun y => terminal.second (m y)) := by
  have h : Family (fun y => fun _ => (m y).val) := Family.bounded
    (hm.subtype_val.comp continuous_fst) (C:=1) (fun y _ => by
      rw [abs_of_nonneg (m y).property.1]; exact (m y).property.2)
  exact (family_0 hm).mul ((Family.const terminal.egv).add (h.mul (Family.const (terminal.egu.pow 2))))

variable [FirstCountableTopology Y] {r v x : Y → ℝ}

lemma cont_norm (hm : Continuous m) (hv : Continuous v) :
    Continuous (fun y => norm (m y) (v y)) :=
  (family_0 hm).continuous_heat hv continuous_const

lemma cont_gain (hm : Continuous m) (hr : Continuous r) (hx : Continuous x) :
    Continuous (fun y => terminal.gain (m y) (r y) (x y)) :=
  ((family_1 hm).continuous_heat hr hx).div
    ((family_0 hm).continuous_heat hr hx) (fun _ => (terminal.k0_pos _ _ _).ne')

lemma cont_susc (hm : Continuous m) (hr : Continuous r) (hx : Continuous x) :
    Continuous (fun y => terminal.susc (m y) (r y) (x y)) :=
  (((family_2 hm).continuous_heat hr hx).div
    ((family_0 hm).continuous_heat hr hx) (fun _ => (terminal.k0_pos _ _ _).ne')).sub
      (hm.subtype_val.mul ((cont_gain hm hr hx).pow 2))

end

def split (f : Leaf → ℝ → ℝ) (m : Coeff) (v t : ℝ) :=
  if t ≤ v then
    H t (fun z => terminal.k0 m (v-t) z * f (terminal.step m (v-t)) z) 0 / norm m v
  else
    exp ((v-t)/2)*H v (fun z => tiltWeight (m.val-1) z *
      H (t-v) (fun u => cosh u*f terminal u) z) 0 / norm m v

def gamma := split (fun l z => l.u z ^ 2)
def curvature := split (fun l z => l.v z ^ 2)

section
variable {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
  {m : Y → Coeff} {v t : Y → ℝ} (hm : Continuous m) (hv : Continuous v) (ht : Continuous t)

include hm hv ht

lemma split_cont {f : Leaf → ℝ → ℝ} (hf : EG (f terminal))
    (h : Family (fun y => f (terminal.step (m y) (v y-t y)))) :
    Continuous (fun y => split f (m y) (v y) (t y)) := by
  have h1 := ((family_0 hm).heat (hv.sub ht)).mul h
  have h2 := (family_weight (hm.subtype_val.sub (continuous_const (y:=(1:ℝ))))
    (fun y => show (m y).val - 1 ≤ 1 by linarith [(m y).property.2])).mul
      ((Family.const (egcosh.mul hf)).heat (ht.sub hv))
  have hn := cont_norm hm hv
  have ha := (h1.continuous_heat ht (continuous_const (y:=(0:ℝ)))).div hn
    (fun y => (norm_pos _ _).ne')
  have hb := ((((hv.sub ht).div_const 2).rexp).mul
    (h2.continuous_heat hv (continuous_const (y:=(0:ℝ))))).div hn (fun y => (norm_pos _ _).ne')
  refine Continuous.if_le ha hb ht hv (fun y he => ?_)
  simp only [he,sub_self,Leaf.step_zero,Leaf.k0,H_zero,terminal_wt,zero_div,exp_zero,one_mul,← mul_assoc,
    shift_weight]

lemma continuous_gamma : Continuous (fun y => gamma (m y) (v y) (t y)) := by
  apply split_cont hm hv ht (f := fun l z => l.u z ^ 2) (terminal.egu.pow 2)
  refine Family.sq (Family.bounded ?_ (C:=1) fun _ => (terminal.step _ _).bu)
  exact cont_gain (hm.comp continuous_fst) ((hv.sub ht).comp continuous_fst) continuous_snd

lemma continuous_curvature : Continuous (fun y => curvature (m y) (v y) (t y)) := by
  apply split_cont hm hv ht (f := fun l z => l.v z ^ 2) (terminal.egv.pow 2)
  refine Family.sq (Family.bounded ?_ (C:=1) fun _ => (terminal.step _ _).av)
  exact cont_susc (hm.comp continuous_fst) ((hv.sub ht).comp continuous_fst) continuous_snd

end

variable (m : Coeff) (v c : ℝ) {t : ℝ}

lemma split_left (f : Leaf → ℝ → ℝ) (ht : t ≤ v) :
    split f m v t = (pre m v).E t (f ((pre m v).P t)) := by
  rw [split,ite_eq_left ht,pre_E]; rfl

lemma split_right (f : Leaf → ℝ → ℝ)
    (hf : ∀ C, f (terminal.shift C) = f terminal) (ha : v ≤ t) (hb : t ≤ c) :
    split f m v t = (post m v c).E t (f ((post m v c).P t)) := by
  rw [post_P _ _ _ hb,hf]
  rcases ha.eq_or_lt with rfl|h
  · rw [post_start _ _ _ hb,split_left _ _ _ le_rfl]
    simp [pre,Window.P]
  rw [post_E _ _ _ hb (ha.trans hb),split,ite_eq_right (not_le.mpr h)]

lemma gamma_left (ht : t ≤ v) : gamma m v t = (pre m v).Γ t :=
  split_left _ _ _ ht

lemma gamma_right (ha : v ≤ t) (hb : t ≤ c) : gamma m v t = (post m v c).Γ t :=
  split_right m v c (fun l x => l.u x^2) (fun _ => rfl) ha hb

lemma curvature_left (ht : t ≤ v) : curvature m v t = (pre m v).Γ' t :=
  split_left _ _ _ ht

lemma curvature_right (ha : v ≤ t) (hb : t ≤ c) :
    curvature m v t = (post m v c).Γ' t :=
  split_right m v c (fun l x => l.v x^2) (fun _ => rfl) ha hb

end
end OddSpin.Heat
