module

public import OddSpin.Control

@[expose] public section
open MeasureTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section
open OneStep

/-! # Joint exponential control under products and Gaussian convolution -/

variable {Y : Type*} [TopologicalSpace Y] {y : Y}
  {f g : Y → ℝ → ℝ}

def Family (f : Y → ℝ → ℝ) : Prop := ∀ y, Local f y

lemma family_cont (h : Continuous (Function.uncurry f))
    (h' : ∀ y, ∃ C, 0 ≤ C ∧ ∀ᶠ r in 𝓝 y, ∀ z, |f r z| ≤ maj C z) : Family f :=
  fun y => ⟨fun _ => h.continuousAt,Eventually.of_forall fun _ =>
    h.comp (continuous_const.prodMk continuous_id),h' y⟩

namespace Family

lemma cont (h : Family f) : Continuous (Function.uncurry f) :=
  continuous_iff_continuousAt.mpr fun p => (h p.1).cont p.2

lemma eg (h : Family f) (y : Y) : EG (f y) := (h y).base

lemma const {u : ℝ → ℝ} (h : EG u) : Family (fun _ : Y => u) := by
  obtain ⟨C,hC,h'⟩ := h.growth
  exact family_cont (h.cont.comp continuous_snd) (fun _ => ⟨C,hC,Eventually.of_forall fun _ => h'⟩)

lemma scalar (c : ℝ) : Family (fun _ : Y => fun _ => c) := const (eg_const c)

lemma mul (hf : Family f) (hg : Family g) :
    Family (fun t x => f t x * g t x) := by
  refine family_cont (hf.cont.mul hg.cont) fun y => ?_
  obtain ⟨A,hA,a⟩ := (hf y).uniform
  obtain ⟨B,hB,b⟩ := (hg y).uniform
  refine ⟨A+B,add_nonneg hA hB,(a.and b).mono fun _ h x => ?_⟩
  rw [abs_mul,← maj_mul]
  exact mul_le_mul (h.1 _) (h.2 _) (abs_nonneg _) (maj_pos _ _).le

lemma add (hf : Family f) (hg : Family g) :
    Family (fun t x => f t x + g t x) := by
  refine family_cont (hf.cont.add hg.cont) fun y => ?_
  obtain ⟨A,hA,a⟩ := (hf y).uniform
  obtain ⟨B,_,b⟩ := (hg y).uniform
  refine ⟨2+max A B,add_nonneg (by norm_num) (le_max_of_le_left hA),(a.and b).mono fun _ h x => ?_⟩
  exact (abs_add_le _ _).trans ((add_le_add (h.1 _) (h.2 _)).trans (maj_add _ _ _))

lemma neg (hf : Family f) : Family (fun t x => -f t x) := by
  simpa only [neg_one_mul] using (scalar (-1)).mul hf

lemma sub (hf : Family f) (hg : Family g) : Family (fun t x => f t x - g t x) := hf.add hg.neg

lemma sq (hf : Family f) : Family (fun t x => f t x ^ 2) := by
  simpa only [pow_two] using hf.mul hf

lemma div (hf : Family f) (a : ℝ) : Family (fun t x => f t x/a) := by
  simpa only [div_eq_mul_inv] using hf.mul (scalar a⁻¹)

lemma bounded (h : Continuous (Function.uncurry f)) {C : ℝ}
    (h' : ∀ t z, |f t z| ≤ C) : Family f :=
  family_cont h fun y => ⟨C,(abs_nonneg _).trans (h' y 0),Eventually.of_forall fun t z =>
    (h' t z).trans (maj_dom ((abs_nonneg _).trans (h' y 0)))⟩

lemma continuous_heat [FirstCountableTopology Y] {v x : Y → ℝ}
    (hf : Family f) (hv : Continuous v) (hx : Continuous x) :
    Continuous (fun y => H (v y) (f y) (x y)) :=
  continuous_iff_continuousAt.mpr fun _ => (hf _).at_heat hv.continuousAt hx.continuousAt

lemma heat [FirstCountableTopology Y] {v : Y → ℝ}
    (hf : Family f) (hv : Continuous v) : Family (fun y => H (v y) (f y)) := by
  refine family_cont ?_ fun y => ?_
  · have h : Family (fun t : Y × ℝ => f t.1) := fun _ => (hf _).pull continuousAt_fst
    exact h.continuous_heat (hv.comp continuous_fst) continuous_snd
  obtain ⟨A,hA,h⟩ := (hf y).uniform
  obtain ⟨B,hB,b⟩ := local_bound (hv.continuousAt (x:=y)).sqrt
  let C := ∫ z, maj (A*B) z ∂normal 1
  have hC : 0 ≤ C := integral_nonneg fun _ => (maj_pos _ _).le
  refine ⟨A+C,add_nonneg hA hC,(h.and b).mono fun t ht x => ?_⟩
  apply abs_integral_le_integral_abs.trans
  have h₁ := integral_mono (((hf.eg t).affine x (√(v t))).int 1).abs
    ((maj_int 1 (A*B)).const_mul (maj A x))
    (fun z => (ht.1 _).trans ((maj_shift hA _ x z).trans
      (mul_le_mul_of_nonneg_left (maj_mono
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht.2) hA) z) (maj_pos _ _).le)))
  rw [integral_const_mul] at h₁
  exact h₁.trans (by rw [← maj_mul]; exact mul_le_mul_of_nonneg_left (maj_dom hC) (maj_pos _ _).le)

end Family

namespace Leaf
variable (l : Leaf) (m : Coeff) (b : ℝ)

lemma family_F : Family (fun t => (l.path m b t).F) := by
  refine family_cont (l.cont_path _ _ continuous_fst continuous_snd) fun y => ?_
  obtain ⟨A,hA,h⟩ := local_bound
    ((l.cont_path m b continuous_id (continuous_const (y := (0:ℝ)))).continuousAt (x:=y))
  refine ⟨A+1,by positivity,h.mono fun r hr z => ?_⟩
  have hz := (l.path m b r).growth z
  change |(l.path m b r).F 0| ≤ A at hr
  unfold maj
  linarith [add_one_le_exp ((A+1)*(1+|z|)),mul_nonneg hA (abs_nonneg z)]

lemma family_u : Family (fun t => (l.path m b t).u) :=
  Family.bounded (l.cont_control _ _ continuous_fst continuous_snd)
    (fun t => (l.path _ _ t).bu)

lemma family_v : Family (fun t => (l.path m b t).v) :=
  Family.bounded (l.cont_curv _ _ continuous_fst continuous_snd)
    (fun t => (l.path _ _ t).av)

lemma family_w : Family (fun t => (l.path m b t).w) := by
  obtain ⟨C,h⟩ := l.bw
  refine Family.bounded ?_ (fun t x => l.cubic_bound (b-t) x m.property h)
  exact continuous_iff_continuousAt.mpr fun _ =>
    l.c_cubic _ (continuousAt_const.sub continuousAt_fst) continuousAt_snd

lemma family_wt : Family (fun t => (l.path m b t).wt m) := by
  simp only [path,wt_step]
  exact (Family.const (l.egwt m)).heat (continuous_const.sub continuous_id)

end Leaf
end
end OddSpin.Heat
