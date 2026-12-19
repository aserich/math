module

public import OddSpin.LocalFamily

@[expose] public section
open Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-! # Test functions for the moving-kernel identity -/

structure Test (b : ℝ) where
  f : ℝ → ℝ → ℝ
  u : ℝ → ℝ → ℝ
  v : ℝ → ℝ → ℝ
  d : ℝ → ℝ → ℝ
  F : Family f
  U : Family u
  V : Family v
  D : Family d
  dx : ∀ t x, HasDerivAt (f t) (u t x) x
  dx2 : ∀ t x, HasDerivAt (u t) (v t x) x
  dt : ∀ t < b, ∀ x, HasDerivAt (fun r => f r x) (d t x) t

namespace Test

variable {b b' : ℝ} (X : Test b)

def gen (t x : ℝ) := X.d t x+X.v t x/2

lemma family_gen : Family X.gen := X.D.add (X.V.div _)

def restrict (h : b' ≤ b) : Test b' where
  f := X.f
  u := X.u
  v := X.v
  d := X.d
  F := X.F
  U := X.U
  V := X.V
  D := X.D
  dx := X.dx
  dx2 := X.dx2
  dt t ht := X.dt t (ht.trans_le h)

def diff (Y : Test b) : Test b where
  f t x := X.f t x - Y.f t x
  u t x := X.u t x - Y.u t x
  v t x := X.v t x - Y.v t x
  d t x := X.d t x - Y.d t x
  F := X.F.sub Y.F
  U := X.U.sub Y.U
  V := X.V.sub Y.V
  D := X.D.sub Y.D
  dx t x := (X.dx t x).sub (Y.dx t x)
  dx2 t x := (X.dx2 t x).sub (Y.dx2 t x)
  dt t ht x := (X.dt t ht x).sub (Y.dt t ht x)

def prod (Y : Test b) : Test b where
  f t x := X.f t x * Y.f t x
  u t x := X.u t x * Y.f t x + X.f t x * Y.u t x
  v t x := X.v t x * Y.f t x + 2*X.u t x * Y.u t x + X.f t x * Y.v t x
  d t x := X.d t x * Y.f t x + X.f t x * Y.d t x
  F := X.F.mul Y.F
  U := (X.U.mul Y.F).add (X.F.mul Y.U)
  V := ((X.V.mul Y.F).add (((Family.scalar 2).mul X.U).mul Y.U)).add (X.F.mul Y.V)
  D := (X.D.mul Y.F).add (X.F.mul Y.D)
  dx t x := (X.dx t x).mul (Y.dx t x)
  dx2 t x := by
    convert ((X.dx2 t x).mul (Y.dx t x)).add ((X.dx t x).mul (Y.dx2 t x)) using 1
    ring
  dt t ht x := (X.dt t ht x).mul (Y.dt t ht x)

lemma gen_prod (Y : Test b) (t x : ℝ) :
    (X.prod Y).gen t x = X.gen t x*Y.f t x + X.u t x*Y.u t x+X.f t x*Y.gen t x := by
  simp only [gen,prod]; ring

lemma heat_shift {s t : ℝ} (hs : s < t) (ht : t < b) (x : ℝ) :
    HasDerivAt (fun r => H (r-s) (X.f r) x) (H (t-s) (X.gen t) x) t := by
  let p := fun r => r+s
  have h : ∀ᶠ r in 𝓝 (t-s), ∀ z, HasDerivAt (fun w => (X.f ∘ p) w z)
      ((X.d ∘ p) r z) r := by
    filter_upwards [Iio_mem_nhds (sub_lt_sub_right ht s)] with r hr
    intro z
    change r < b-s at hr
    simpa only [Function.comp_def,p,mul_one] using!
      (X.dt (r+s) (by linarith) z).comp r ((hasDerivAt_id' r).add_const s)
  have hj := flow (f := X.f ∘ p) (g := X.d ∘ p) (sub_pos.mpr hs)
    ((X.F _).pull (φ:=p) (by unfold p; fun_prop))
    ((X.D _).pull (φ:=p) (by unfold p; fun_prop)) h (X.U.eg (t-s+s)) (X.V.eg (t-s+s))
    (X.dx (t-s+s)) (X.dx2 (t-s+s)) x
  have hk := hj.comp t ((hasDerivAt_id' t).sub_const s)
  simp only [Function.comp_def,p,sub_add_cancel,mul_one] at hk
  have he : X.gen t = fun z => X.d t z + (1/2)*X.v t z := by
    ext z; simp [gen]; ring
  rw [he,H_add _ _ (X.D.eg t) ((eg_const (1/2)).mul (X.V.eg t)),H_mul,one_div,inv_mul_eq_div]
  exact hk

end Test

namespace Leaf
variable (l : Leaf) (m : Coeff) (b : ℝ)

def site : Test b where
  f t := (l.path m b t).F
  u t := (l.path m b t).u
  v t := (l.path m b t).v
  d t x := -((l.path m b t).v x + m.val*((l.path m b t).u x)^2)/2
  F := l.family_F m b
  U := l.family_u m b
  V := l.family_v m b
  D := ((l.family_v m b).add ((Family.scalar _).mul (l.family_u m b).sq)).neg.div _
  dx t := (l.path m b t).dF
  dx2 t := (l.path m b t).du
  dt _ ht := l.path_F m b ht

def field : Test b where
  f t := (l.path m b t).u
  u t := (l.path m b t).v
  v t := (l.path m b t).w
  d t x := -((l.path m b t).w x + 2*m.val*(l.path m b t).u x*(l.path m b t).v x)/2
  F := l.family_u m b
  U := l.family_v m b
  V := l.family_w m b
  D := ((l.family_w m b).add (((Family.scalar _).mul (l.family_u m b)).mul
    (l.family_v m b))).neg.div _
  dx t := (l.path m b t).du
  dx2 t := (l.path m b t).dv
  dt _ ht := l.path_u m b ht

def tilt : Test b where
  f t := (l.path m b t).wt m
  u t x := m.val*(l.path m b t).first m x
  v t x := m.val*(l.path m b t).second m x
  d t x := -(m.val*(l.path m b t).second m x)/2
  F := l.family_wt m b
  U := (Family.scalar _).mul ((l.family_wt m b).mul (l.family_u m b))
  V := (Family.scalar _).mul ((l.family_wt m b).mul
    ((l.family_v m b).add ((Family.scalar _).mul (l.family_u m b).sq)))
  D := ((Family.scalar _).mul ((l.family_wt m b).mul
    ((l.family_v m b).add ((Family.scalar _).mul (l.family_u m b).sq)))).neg.div _
  dx t := (l.path m b t).dw m
  dx2 t x := ((l.path m b t).d1 m x).const_mul _
  dt t ht x := by
    unfold wt
    convert ((l.path_F m b ht x).const_mul m.val).exp using 1
    unfold second wt; ring

lemma tilt_gen (t x : ℝ) : (l.tilt m b).gen t x = 0 := by simp only [Test.gen,tilt]; ring

end Leaf
end
end OddSpin.Heat
