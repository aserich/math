module

public import OddSpin.HjPDE

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real

namespace OddSpin.HJ
noncomputable section

variable {Q : Type*} [TopologicalSpace Q]
variable {b t η τ : ℝ} {D : Projection Q} {f : ℝ → Q → ℝ}

theorem diff_upper (hb : Small b) (A : Coeff) {S w d : ℝ}
    (hs : 1 ≤ S) (hw : 0 ≤ w) (hwu : w ≤ 6*S)
    (hd : 0 ≤ d) (hdu : d ≤ 2*S) :
    hamiltonian b (A.u+d) (A.v+d) (w+d) ≤ hamiltonian b A.u A.v w + 24*S*d := by
  have hc : cross b * ((A.u+A.v)*d + d^2) ≤ (A.u+A.v)*d + d^2 :=
    mul_le_of_le_one_left (by rw [A.uv];positivity) hb.cross_one
  have h1 : b * ((A.u+w)*d+d^2) ≤ (A.u+w)*d+d^2 :=
    mul_le_of_le_one_left (by have := A.up; positivity) hb.unit
  have hu : A.u+w ≤ 7*S := by linarith [A.us]
  unfold hamiltonian
  linarith [mul_le_mul_of_nonneg_right hu hd, mul_le_mul_of_nonneg_right hdu hd,
    mul_le_mul_of_nonneg_right hs hd,congrArg (fun x : ℝ => x*d) A.uv]

theorem strict_upper (hb : Small b) (A : Coeff) {x y z : ℝ}
    (hp : 0 ≤ x) (hq : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 ≤ t) (ht : t < 2) (he : 0 < η) (he' : η*exp 128 ≤ 1) :
    let S := 1+x+y+z
    let d := 2*(η*exp (64*t))*S
    hamiltonian b (A.u+d) (A.v+d) (A.slope b t z+d) <
    hamiltonian b A.u A.v (A.slope b t z)+64*(η*exp (64*t))*S^2+η/(2-t)^2 := by
  let S := 1+x+y+z
  let a := η*exp (64*t)
  have hc : 1 ≤ S := by unfold S;linarith
  have hv : 0 < S := by linarith
  have ha : 0 < a := by unfold a;positivity
  have ha' : a ≤ 1 :=
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith : 64*t ≤ 128)) he.le).trans he'
  have hu : 0 ≤ A.slope b t z := by
    unfold Coeff.slope
    have := A.up;have := A.cp;have := hb.pos
    positivity
  have hm : A.slope b t z ≤ 6*S := by
    have h1 : b*A.u ≤ 1 := (mul_le_of_le_one_left A.up hb.unit).trans A.us
    unfold Coeff.slope S
    linarith [A.cs,mul_le_mul_of_nonneg_right h1 hs]
  have h := diff_upper hb A hc hu hm (show 0 ≤ 2*a*S by positivity)
     (by nlinarith)
  change hamiltonian _ (A.u+2*a*S) (A.v+2*a*S) (A.slope b t z+2*a*S) < _+64*a*S^2+_
  linarith [show 0 < a*S^2 by positivity, div_nonneg he.le (sq_nonneg (2-t))]

def shiftedDiff (D : Projection Q) (f : ℝ → Q → ℝ)
    (A : Coeff) (b η τ : ℝ) (p : ℝ × Q) :=
  f (τ+p.1) p.2 - A.test b η (p.1,D.x p.2,D.y p.2,D.z p.2)

theorem no_local (hb : Small b) (hf : Subsolution b D f)
    (A : Coeff) (hτ : 0 ≤ τ) (hs : 0 < t) (ht : t < 2) (q : Q)
    (he : 0 < η) (he' : η*exp 128 ≤ 1) :
    ¬ IsLocalMax (shiftedDiff D f A b η τ) (t,q) := by
  intro h
  have hx := D.xp q
  have hy := D.yp q
  have hz := D.zp q
  have hup := A.up
  have hvp := A.vp
  have hw : 0 ≤ A.slope b t (D.z q) := by
    unfold Coeff.slope
    have := A.cp;have := hb.pos
    positivity
  have hv := hf.viscosity τ t hτ hs q (A.test b η) _ _ _ _
    (A.ctest _ _ _ _ _ _ ht) (A.dt _ _ _ _ _ _ ht)
    (A.dx _ _ _ _ _ _) (A.dy _ _ _ _ _ _) (A.dz _ _ _ _ _ _)
    (by positivity) (by positivity) (by positivity) h
  exact (strict_upper hb A hx hy hz hs.le ht he he').not_ge hv

theorem layer_lower (hb : Small b) (A : Coeff) (D : Projection Q) (q : Q)
    (ht : 0 ≤ t) :
    A.k ≤ A.layer b t (D.x q) (D.y q) (D.z q) := by
  have h1 := D.xp q;have h2 := D.yp q;have h3 := D.zp q
  have hu := A.up;have hv := A.vp;have hc := A.cp;have hp := hb.pos
  unfold Coeff.layer cross
  linarith [show 0 ≤ A.u*D.x q by positivity,show 0 ≤ A.v*D.y q by positivity,
    sq_nonneg (D.z q+b*A.u*t),show 0 ≤ A.c*(D.z q+b*A.u*t) by positivity,
    show 0 ≤ t*((A.u+A.v)^2 + 3/2*b^2*A.u*A.v) by positivity]

end
end OddSpin.HJ

