module

public import OddSpin.HeatFlow

@[expose] public section
open Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-!
# Regular terminal data for the Gaussian recursion

Subtracting u² from the curvature bound is what makes the bounds on
the first two derivatives independent of the number of intervals.
The bound on the third derivative need only be finite at fixed mesh.
-/

structure Leaf where
  F : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  w : ℝ → ℝ
  dF : ∀ x, HasDerivAt F (u x) x
  du : ∀ x, HasDerivAt u (v x) x
  dv : ∀ x, HasDerivAt v (w x) x
  cw : Continuous w
  bp : ∀ x, 0 ≤ v x
  bv : ∀ x, v x ≤ 1 - u x ^ 2
  bw : ∃ C : ℝ, ∀ x, |w x| ≤ C

lemma tanh_deriv (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  have he : tanh = sinh / cosh := by ext z; exact tanh_eq_sinh_div_cosh z
  rw [tanh_eq_sinh_div_cosh,he]
  convert h using 1
  have := cosh_pos x
  field_simp

lemma tanh_curv (x : ℝ) : 0 ≤ 1 - tanh x ^ 2 :=
  sub_nonneg.mpr (by simpa using (show |tanh x|^2 ≤ 1 from pow_le_one₀ (abs_nonneg _) (abs_tanh_lt_one x).le))

def terminal : Leaf where
  F x := log (cosh x)
  u := tanh
  v x := 1-tanh x ^ 2
  w x := -2*tanh x*(1-tanh x ^ 2)
  dF x := by rw [tanh_eq_sinh_div_cosh]; exact (hasDerivAt_cosh x).log (cosh_pos x).ne'
  du := tanh_deriv
  dv x := by convert ((tanh_deriv x).pow 2).const_sub 1 using 1; norm_num
  cw := by have := OneStep.tanh_cont; fun_prop
  bp := tanh_curv
  bv _ := le_rfl
  bw := by
    refine ⟨2,fun x => ?_⟩
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (tanh_curv x)]
    norm_num
    have hh := mul_le_mul (abs_tanh_lt_one x).le
      (show 1-tanh x^2 ≤ 1 by linarith [sq_nonneg (tanh x)]) (tanh_curv x) zero_le_one
    linarith

namespace Leaf

variable (l : Leaf)

@[fun_prop] lemma cF : Continuous l.F := continuous_iff_continuousAt.mpr fun x =>
  (l.dF x).continuousAt
@[fun_prop] lemma cu : Continuous l.u := continuous_iff_continuousAt.mpr fun x =>
  (l.du x).continuousAt
@[fun_prop] lemma cv : Continuous l.v := continuous_iff_continuousAt.mpr fun x =>
  (l.dv x).continuousAt

lemma bu (x : ℝ) : |l.u x| ≤ 1 := by
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  linarith [l.bp x,l.bv x]

lemma av (x : ℝ) : |l.v x| ≤ 1 := by
  rw [abs_of_nonneg (l.bp _)]
  linarith [l.bv x,sq_nonneg (l.u x)]

lemma lip (x y : ℝ) : |l.F x-l.F y| ≤ |x-y| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (l.dF z).hasDerivWithinAt) (fun z _ => (norm_eq_abs _).trans_le (l.bu z))
    (mem_univ y) (mem_univ x)
  simpa [norm_eq_abs] using h

lemma growth (x : ℝ) : |l.F x| ≤ |l.F 0| + |x| := by
  have h := l.lip x 0
  rw [sub_zero] at h
  linarith [abs_sub_le (l.F x) (l.F 0) 0,abs_nonneg (l.F 0), abs_add_le (l.F x-l.F 0) (l.F 0),
    show |l.F x-l.F 0+l.F 0| = |l.F x| by rw [sub_add_cancel]]

lemma egF : EG l.F :=
  eg_linear l.cF (by positivity : 0 ≤ |l.F 0|+1)
    (fun x => by linarith [l.growth x,mul_nonneg (abs_nonneg (l.F 0)) (abs_nonneg x)])
lemma egu : EG l.u := EG.bdd l.cu l.bu
lemma egv : EG l.v := EG.bdd l.cv l.av
lemma egw : EG l.w := by
  obtain ⟨_,h⟩ := l.bw
  exact EG.bdd l.cw h

def wt (m z : ℝ) := exp (m*l.F z)

lemma wt_pos (m z : ℝ) : 0 < l.wt m z := exp_pos _

lemma egwt (m : ℝ) : EG (l.wt m) := by
  apply eg_exp (continuous_const.mul l.cF) (by positivity : 0 ≤ |m| * (|l.F 0|+1))
  intro x
  apply (le_abs_self _).trans
  rw [Pi.mul_apply,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    linarith [l.growth x,mul_nonneg (abs_nonneg (l.F 0)) (abs_nonneg x)]) (abs_nonneg _)

def first (m z : ℝ) := l.wt m z * l.u z
def second (m z : ℝ) := l.wt m z * (l.v z + m*l.u z^2)
def third (m z : ℝ) := l.wt m z * (l.w z + 3*m*l.u z*l.v z + m^2*l.u z^3)

lemma eg1 (m : ℝ) : EG (l.first m) := (l.egwt m).mul l.egu
lemma eg2 (m : ℝ) : EG (l.second m) :=
  (l.egwt m).mul (l.egv.add ((eg_const m).mul (l.egu.pow 2)))
lemma eg3 (m : ℝ) : EG (l.third m) :=
  (l.egwt m).mul ((l.egw.add (((eg_const (3*m)).mul l.egu).mul l.egv)).add
    ((eg_const (m^2)).mul (l.egu.pow 3)))

lemma dw (m z : ℝ) : HasDerivAt (l.wt m) (m*l.first m z) z := by
  unfold wt first
  convert ((l.dF z).const_mul m).exp using 1
  unfold wt; ring

lemma d1 (m z : ℝ) : HasDerivAt (l.first m) (l.second m z) z := by
  convert (l.dw m z).mul (l.du z) using 1
  · rfl
  unfold first second; ring

lemma d2 (m z : ℝ) : HasDerivAt (l.second m) (l.third m z) z := by
  convert (l.dw m z).mul ((l.dv z).add (((l.du z).pow 2).const_mul m)) using 1
  · rfl
  simp only [first,third,Pi.add_apply,Pi.pow_apply]; ring

end Leaf
end
end OddSpin.Heat
