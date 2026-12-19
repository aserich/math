module

public import OddSpin.TiltedNormal
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
open MeasureTheory ProbabilityTheory Real Filter Topology
namespace OddSpin.Heat
noncomputable section
open OneStep

/-! # A common class for Gaussian integrals and differentiated integrals -/

def maj (A x : ℝ) := exp (A*(1+|x|))

lemma maj_pos (A x : ℝ) : 0 < maj A x := exp_pos _

lemma maj_mono {A B : ℝ} (h : A ≤ B) (x : ℝ) : maj A x ≤ maj B x :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by positivity))

lemma maj_mul (A B x : ℝ) : maj A x * maj B x = maj (A+B) x := by
  simp only [maj,add_mul,exp_add]

lemma maj_dom {A x : ℝ} (h : 0 ≤ A) : A ≤ maj A x := by
  unfold maj
  linarith [add_one_le_exp (A*(1+|x|)),mul_nonneg h (abs_nonneg x)]

lemma le_maj (x : ℝ) : |x| ≤ maj 1 x := by
  unfold maj
  linarith [add_one_le_exp (1*(1+|x|))]

lemma maj_add (A B x : ℝ) : maj A x + maj B x ≤ maj (2 + max A B) x := by
  calc
    _ ≤ 2 * maj (max A B) x := by
      linarith [maj_mono (le_max_left A B) x,maj_mono (le_max_right A B) x]
    _ ≤ _ := by
      rw [← maj_mul]
      exact mul_le_mul_of_nonneg_right (maj_dom (by norm_num)) (maj_pos _ _).le

lemma maj_affine {A M b c : ℝ} (hA : 0 ≤ A) (hb : |b| ≤ M) (hc : |c| ≤ M)
    (x : ℝ) : maj A (b+c*x) ≤ maj (A*(1+M)) x := by
  unfold maj
  apply exp_le_exp.mpr
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA
  have h := abs_add_le b (c*x)
  rw [abs_mul] at h
  linarith [mul_le_mul_of_nonneg_right hc (abs_nonneg x),abs_nonneg x]

@[fun_prop] lemma maj_cont (A : ℝ) : Continuous (maj A) := by
  unfold maj; fun_prop

lemma maj_int (v A : ℝ) : Integrable (maj A) (normal v) := by
  have h : Integrable (fun x => exp A * (exp (A*x) + exp (-A*x))) (normal v) :=
    ((integrable_exp_mul_gaussianReal A).add (integrable_exp_mul_gaussianReal (-A))).const_mul _
  apply h.mono' (maj_cont _).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (maj_pos _ _),maj,mul_add,mul_one,exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rcases le_total x 0 with hx|hx
  · rw [abs_of_nonpos hx,mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (exp_pos _).le

structure EG (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  growth : ∃ A, 0 ≤ A ∧ ∀ x, |f x| ≤ maj A x

variable {f g : ℝ → ℝ}

lemma EG.int (hf : EG f) (v : ℝ) : Integrable f (normal v) := by
  obtain ⟨A,_,h⟩ := hf.growth
  exact (maj_int v A).mono' hf.cont.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (h x))

lemma EG.bdd (hc : Continuous f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) : EG f :=
  ⟨hc,C,(abs_nonneg _).trans (hb 0),fun x => (hb x).trans
    (maj_dom ((abs_nonneg _).trans (hb x)))⟩

lemma eg_const (c : ℝ) : EG (fun _ => c) := EG.bdd continuous_const fun _ => le_rfl

lemma eg_id : EG (fun x => x) := ⟨continuous_id,1,zero_le_one,le_maj⟩

lemma EG.mul (hf : EG f) (hg : EG g) : EG (fun x => f x * g x) := by
  obtain ⟨A,ha,ha'⟩ := hf.growth
  obtain ⟨B,hb,hb'⟩ := hg.growth
  refine ⟨hf.cont.mul hg.cont,A+B,by positivity,fun x => ?_⟩
  rw [abs_mul,← maj_mul]
  exact mul_le_mul (ha' _) (hb' _) (abs_nonneg _) (maj_pos _ _).le

lemma EG.add (hf : EG f) (hg : EG g) : EG (fun x => f x + g x) := by
  obtain ⟨A,ha,ha'⟩ := hf.growth
  obtain ⟨B,hb,hb'⟩ := hg.growth
  exact ⟨hf.cont.add hg.cont,2+max A B,add_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (le_max_of_le_left ha),fun x => (abs_add_le _ _).trans
      ((add_le_add (ha' _) (hb' _)).trans (maj_add A B x))⟩

lemma EG.neg (hf : EG f) : EG (fun x => -f x) := by
  simpa only [neg_one_mul] using (eg_const (-1)).mul hf

lemma EG.sub (hf : EG f) (hg : EG g) : EG (fun x => f x - g x) := hf.add hg.neg

lemma EG.pow (hf : EG f) (n : ℕ) : EG (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using eg_const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma EG.affine (hf : EG f) (b c : ℝ) : EG (fun x => f (b+c*x)) := by
  obtain ⟨A,ha,ha'⟩ := hf.growth
  exact ⟨hf.cont.comp (by fun_prop : Continuous fun x => b+c*x),
    A*(1+max |b| |c|),by positivity,fun x => (ha' _).trans
      (maj_affine ha (le_max_left _ _) (le_max_right _ _) x)⟩

lemma EG.shift (hf : EG f) (b : ℝ) : EG (fun x => f (b+x)) := by
  simpa only [one_mul] using hf.affine b 1

lemma eg_linear (hc : Continuous f) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ x, |f x| ≤ A*(1+|x|)) : EG f :=
  ⟨hc,A,ha,fun x => (h x).trans (by unfold maj; linarith [add_one_le_exp (A*(1+|x|))])⟩

lemma eg_exp (hc : Continuous f) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ x, f x ≤ A*(1+|x|)) : EG (fun x => exp (f x)) :=
  ⟨Real.continuous_exp.comp hc,A,ha,fun x => by rw [abs_of_pos (exp_pos _)]; exact exp_le_exp.mpr (h x)⟩

end
end OddSpin.Heat
