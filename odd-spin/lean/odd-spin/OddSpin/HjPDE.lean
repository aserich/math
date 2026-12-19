module

public import OddSpin.HjProfile

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real

namespace OddSpin.HJ
noncomputable section

/-!
On the grid cone take X = ρ/K ∑ q_{j,11}, Y = ρ/K ∑ q_{j,22}
and Z = q_{K,33}. We retain just the scalar tests of these coordinates,
with the other entries of the path still in the underlying space Q.
-/
structure Projection (Q : Type*) [TopologicalSpace Q] where
  x : Q → ℝ
  y : Q → ℝ
  z : Q → ℝ
  xp : ∀ q, 0 ≤ x q
  yp : ∀ q, 0 ≤ y q
  zp : ∀ q, 0 ≤ z q
  xc : Continuous x
  yc : Continuous y
  zc : Continuous z
  compact : ∀ R, IsCompact {q | 1+x q+y q+z q ≤ R}

variable {Q : Type*} [TopologicalSpace Q]

def Projection.size (D : Projection Q) (q : Q) := 1+D.x q+D.y q+D.z q

theorem Projection.large (D : Projection Q) (q : Q) : 1 ≤ D.size q := by
  unfold size;linarith [D.xp q,D.yp q,D.zp q]

theorem Projection.csize (D : Projection Q) : Continuous D.size :=
  ((continuous_const.add D.xc).add D.yc).add D.zc

def hamiltonian (b u v w : ℝ) := (u+v)^2+cross b*u*v+b*u*w

abbrev Four := ℝ × ℝ × ℝ × ℝ

/-- Only the viscosity subsolution property for nonnegative partial derivatives
    of tests that lift to matrix paths is used. It is local in time and space. -/
structure Subsolution (b : ℝ) (D : Projection Q) (f : ℝ → Q → ℝ) : Prop where
  cont : Continuous (Function.uncurry f)
  growth : ∃ L : ℝ, 1 ≤ L ∧ ∀ t, 0 ≤ t → t ≤ 3 → ∀ q, f t q ≤ L*D.size q
  viscosity : ∀ τ t : ℝ, 0 ≤ τ → 0 < t → ∀ (q : Q) (φ : Four → ℝ)
      (d u v w : ℝ), ContDiffAt ℝ 2 φ (t,D.x q,D.y q,D.z q) →
      HasDerivAt (fun s => φ (s,D.x q,D.y q,D.z q)) d t →
      HasDerivAt (fun x => φ (t,x,D.y q,D.z q)) u (D.x q) →
      HasDerivAt (fun y => φ (t,D.x q,y,D.z q)) v (D.y q) →
      HasDerivAt (fun z => φ (t,D.x q,D.y q,z)) w (D.z q) →
      0 ≤ u → 0 ≤ v → 0 ≤ w →
      IsLocalMax (fun p : ℝ × Q => f (τ+p.1) p.2 -
        φ (p.1,D.x p.2,D.y p.2,D.z p.2)) (t,q) → d ≤ hamiltonian b u v w

structure Coeff where
  u : ℝ
  v : ℝ
  c : ℝ
  k : ℝ
  up : 0 ≤ u
  vp : 0 ≤ v
  uv : u+v=1
  cp : 0 ≤ c
  cs : c ≤ 2

namespace Coeff
variable (A : Coeff)

theorem us : A.u ≤ 1 := by linarith [A.uv,A.vp]
theorem vs : A.v ≤ 1 := by linarith [A.uv,A.up]

def layer (b t x y z : ℝ) :=
  A.u*x+A.v*y+((z+b*A.u*t)^2+A.c*(z+b*A.u*t)+A.k)
    + t*((A.u+A.v)^2 + cross b*A.u*A.v)

def slope (b t z : ℝ) := 2*(z+b*A.u*t)+A.c

def test (b η : ℝ) (p : Four) :=
  A.layer b p.1 p.2.1 p.2.2.1 p.2.2.2 +
    η*exp (64*p.1)*(1+p.2.1+p.2.2.1+p.2.2.2)^2 + η/(2-p.1)

theorem ctest (b η x y z t : ℝ) (ht : t < 2) :
    ContDiffAt ℝ 2 (A.test b η) (t,x,y,z) := by
  unfold test layer
  apply ContDiffAt.add
  · fun_prop
  · apply ContDiffAt.div
    · fun_prop
    · fun_prop
    · exact (sub_pos.mpr ht).ne'

theorem dx (b η x y z t : ℝ) :
    HasDerivAt (fun s => A.test b η (t,s,y,z))
      (A.u+2*(η*exp (64*t))*(1+x+y+z)) x := by
  have hh := hasDerivAt_id' x
  unfold test layer
  convert (((((hh.const_mul A.u).add_const (A.v*y)).add_const ((z+b*A.u*t)^2+A.c*(z+b*A.u*t)+A.k)).add_const (t*((A.u+A.v)^2 + cross b*A.u*A.v))).add
    (((((hh.const_add 1).add_const y).add_const z).pow 2).const_mul (η*exp (64*t)))).add_const (η/(2-t)) using 1
  norm_num;ring

theorem dy (b η x y z t : ℝ) :
    HasDerivAt (fun s => A.test b η (t,x,s,z))
      (A.v+2*(η*exp (64*t))*(1+x+y+z)) y := by
  have hh := hasDerivAt_id' y
  unfold test layer
  convert (((((hh.const_mul A.v).const_add (A.u*x)).add_const ((z+b*A.u*t)^2+A.c*(z+b*A.u*t)+A.k)).add_const (t*((A.u+A.v)^2 + cross b*A.u*A.v))).add
    ((((hh.const_add (1+x)).add_const z).pow 2).const_mul (η*exp (64*t)))).add_const (η/(2-t)) using 1
  norm_num;ring

theorem dz (b η x y z t : ℝ) :
    HasDerivAt (fun s => A.test b η (t,x,y,s))
      (A.slope b t z+2*(η*exp (64*t))*(1+x+y+z)) z := by
  have hh := hasDerivAt_id' z
  have hu := hh.add_const (b*A.u*t)
  unfold test layer slope
  convert ((((((hu.pow 2).add (hu.const_mul A.c)).add_const A.k).const_add
        (A.u*x+A.v*y)).add_const (t*((A.u+A.v)^2 + cross b*A.u*A.v))).add
       (((hh.const_add (1+x+y)).pow 2).const_mul (η*exp (64*t)))).add_const (η/(2-t)) using 1
  norm_num;ring

theorem dt (b η x y z t : ℝ) (ht : t < 2) :
    HasDerivAt (fun s => A.test b η (s,x,y,z))
      (hamiltonian b A.u A.v (A.slope b t z)+
        64*(η*exp (64*t))*(1+x+y+z)^2+η/(2-t)^2) t := by
  have hh := hasDerivAt_id' t
  have hu := (hh.const_mul (b*A.u)).const_add z
  have hv := (hasDerivAt_const t η).div (hh.const_sub 2) (sub_pos.mpr ht).ne'
  unfold test layer slope hamiltonian
  convert ((((((hu.pow 2).add (hu.const_mul A.c)).add_const A.k).const_add
        (A.u*x+A.v*y)).add (hh.mul_const ((A.u+A.v)^2 + cross b*A.u*A.v))).add
        ((((hh.const_mul 64).exp.const_mul η).mul_const ((1+x+y+z)^2)))).add hv using 1
  norm_num;ring

end Coeff

end
end OddSpin.HJ

