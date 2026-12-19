module

public import OddSpin.HeatTest

@[expose] public section
open Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-!
# Transition kernels on a constant-coefficient interval

A starting measure proportional to a Gaussian times the initial
exponential times a positive density suffices at both parts of the
one-step reference profile. The normalizing factor is constant in time.
-/

structure Window where
  a : ℝ
  b : ℝ
  m : Coeff
  l : Leaf
  ϕ : ℝ → ℝ
  hϕ : EG ϕ
  pos : ∀ x, 0 < ϕ x

namespace Window

variable (W : Window)

def P (t : ℝ) := W.l.path W.m W.b t
def w (t : ℝ) := (W.P t).wt W.m
def raw (t : ℝ) (f : ℝ → ℝ) :=
  H W.a (fun x => W.ϕ x * H (t-W.a) f x) 0
def Z := W.raw W.a (W.w W.a)
def E (t : ℝ) (f : ℝ → ℝ) := W.raw t (fun x => W.w t x * f x)/W.Z

lemma ew (t : ℝ) : EG (W.w t) := (W.P t).egwt W.m
lemma w_pos (t x : ℝ) : 0 < W.w t x := (W.P t).wt_pos _ _
lemma raw_start (f : ℝ → ℝ) : W.raw W.a f = H W.a (fun x => W.ϕ x*f x) 0 := by
  simp [raw]

lemma Z_pos : 0 < W.Z := by
  rw [Z,raw_start]
  exact H_pos _ _ (W.hϕ.mul (W.ew _)) (fun x => mul_pos (W.pos x) (W.w_pos _ _))

lemma raw_w {t : ℝ} (ht : t ∈ Icc W.a W.b) : W.raw t (W.w t) = W.Z := by
  rw [Z,raw_start,raw]
  congr 1
  funext x
  unfold w P Leaf.path
  rw [Leaf.wt_step,Leaf.wt_step,H_add_time (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
    (W.l.egwt W.m),show t-W.a+(W.b-t)=W.b-W.a by ring]

lemma raw_scale (t r : ℝ) (f : ℝ → ℝ) :
    W.raw t (fun x => r*f x) = r*W.raw t f := by
  rw [raw,raw,← H_mul]
  congr 1
  ext x
  rw [H_mul]
  ring

variable {f g : ℝ → ℝ}

lemma raw_add (t : ℝ) (hf : EG f) (hg : EG g) :
    W.raw t (fun x => f x + g x) = W.raw t f + W.raw t g := by
  simp only [raw,H_add _ _ hf hg,mul_add]
  exact H_add _ _ (W.hϕ.mul (hf.heat _)) (W.hϕ.mul (hg.heat _))

lemma raw_mono (t : ℝ) (hf : EG f) (hg : EG g) (hc : ∀ x, f x ≤ g x) :
    W.raw t f ≤ W.raw t g :=
  H_mono _ _ (W.hϕ.mul (hf.heat _)) (W.hϕ.mul (hg.heat _))
    (fun x => mul_le_mul_of_nonneg_left (H_mono _ _ hf hg hc) (W.pos x).le)

lemma const {t : ℝ} (ht : t ∈ Icc W.a W.b) (r : ℝ) : W.E t (fun _ => r) = r := by
  unfold E
  simp only [mul_comm _ r]
  rw [raw_scale,raw_w _ ht,mul_div_cancel_right₀ _ W.Z_pos.ne']

lemma scale (t r : ℝ) (f : ℝ → ℝ) : W.E t (fun x => r*f x) = r*W.E t f := by
  unfold E
  simp only [mul_left_comm _ r]
  rw [raw_scale,mul_div_assoc]

lemma add (t : ℝ) (hf : EG f) (hg : EG g) :
    W.E t (fun x => f x + g x) = W.E t f + W.E t g := by
  simp only [E,mul_add,raw_add _ _ ((W.ew t).mul hf) ((W.ew t).mul hg),add_div]

lemma sub (t : ℝ) (hf : EG f) (hg : EG g) :
    W.E t (fun x => f x - g x) = W.E t f - W.E t g := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    (W.add t hf ((eg_const (-1)).mul hg)).trans (by rw [W.scale,neg_one_mul])

lemma mono (t : ℝ) (hf : EG f) (hg : EG g) (hc : ∀ x, f x ≤ g x) :
    W.E t f ≤ W.E t g :=
  div_le_div_of_nonneg_right (W.raw_mono _ ((W.ew _).mul hf) ((W.ew _).mul hg)
    (fun x => mul_le_mul_of_nonneg_left (hc x) (W.w_pos _ _).le)) W.Z_pos.le

lemma bound {t C : ℝ} (ht : t ∈ Icc W.a W.b) (hf : EG f) (hc : ∀ x, |f x| ≤ C) :
    |W.E t f| ≤ C := by
  rw [abs_le]
  exact ⟨(W.const ht _).symm.trans_le (W.mono _ (eg_const _) hf fun x => (abs_le.mp (hc x)).1),
    (W.mono _ hf (eg_const _) fun x => (abs_le.mp (hc x)).2).trans_eq (W.const ht _)⟩

lemma raw_cont {F : ℝ → ℝ → ℝ} (hf : Family F) :
    Continuous fun t => W.raw t (F t) :=
  ((Family.const W.hϕ).mul (hf.heat (continuous_id.sub continuous_const))).continuous_heat
    continuous_const continuous_const

lemma E_cont {F : ℝ → ℝ → ℝ} (hf : Family F) :
    Continuous fun t => W.E t (F t) :=
  (W.raw_cont ((W.l.family_wt W.m W.b).mul hf)).div_const _

lemma raw_deriv {b t : ℝ} (X : Test b) (ha : W.a < t) (ht : t < b) :
    HasDerivAt (fun s => W.raw s (X.f s)) (W.raw t (X.gen t)) t := by
  have h : Continuous (fun r : ℝ => r-W.a) := by fun_prop
  apply param_deriv (((Family.const W.hϕ).mul (X.F.heat h)) t)
    (((Family.const W.hϕ).mul (X.family_gen.heat h)) t)
  filter_upwards [Ioo_mem_nhds ha ht] with r hr
  exact fun z => (X.heat_shift hr.1 hr.2 z).const_mul _

def drift {b : ℝ} (X : Test b) (t x : ℝ) :=
  X.gen t x + W.m.val * (W.P t).u x * X.u t x

lemma drift_eg {b t : ℝ} (X : Test b) : EG (W.drift X t) :=
  (X.family_gen.eg t).add (((eg_const _).mul (W.P t).egu).mul (X.U.eg _))

/-- For any admissible probe the tilted derivative is a heat derivative
plus the drift m u. This is the deterministic substitute for Itô's formula. -/
theorem derivative {b t : ℝ} (X : Test b) (h : b ≤ W.b) (ha : W.a < t) (ht : t < b) :
    HasDerivAt (fun s => W.E s (X.f s)) (W.E t (W.drift X t)) t := by
  let Y := ((W.l.tilt W.m W.b).restrict h).prod X
  have he : Y.gen t = fun x => W.w t x * W.drift X t x := by
    ext x
    unfold Y
    rw [Test.gen_prod]
    have hh : ((W.l.tilt W.m W.b).restrict h).gen t x = 0 := W.l.tilt_gen _ _ _ _
    rw [hh]
    simp only [Test.restrict,Leaf.tilt,drift,w,P,Leaf.first]
    ring
  have hd := (W.raw_deriv Y ha ht).div_const W.Z
  rw [he] at hd
  exact hd

end Window
end
end OddSpin.Heat
