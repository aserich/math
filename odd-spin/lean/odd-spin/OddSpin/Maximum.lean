module

public import OddSpin.HeatStep
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
open Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-!
# A backward comparison principle with one shared heat direction

The variables x and y move together in the diffusion. They can have
different bounded drifts. We test a negative minimum after adding a
strict supersolution growing quadratically in space. This will let us
prove the control comparison without stochastic integrals.
-/

lemma right_min {f : ℝ → ℝ} {a b u : ℝ} (hab : a < b)
    (hf : HasDerivAt f u a) (h : ∀ x ∈ Icc a b, f a ≤ f x) : 0 ≤ u := by
  apply ge_of_tendsto hf.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by linarith : 0 < b-a))] with t ht ht'
  change 0 < t at ht
  change t < b-a at ht'
  exact mul_nonneg (inv_nonneg.mpr ht.le)
    (sub_nonneg.mpr (h _ ⟨by linarith,by linarith⟩))

lemma minimum_second {f g : ℝ → ℝ} {u : ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : HasDerivAt g u 0) (h : ∀ x, f 0 ≤ f x) : 0 ≤ u := by
  have hm : IsLocalMin f 0 := Eventually.of_forall h
  have h0 := hm.hasDerivAt_eq_zero (hf 0)
  by_contra! hu
  obtain ⟨b,hb,hi⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hg.tendsto_slope_zero_right.eventually (gt_mem_nhds hu))
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope f g (show 0 < b from hb)
    hc.continuousOn (fun x _ => hf x)
  have hn : 0 ≤ g z := by rw [hz']; exact div_nonneg (sub_nonneg.mpr (h _)) (sub_nonneg.mpr hb.le)
  have hn' := hi (show z ∈ Ioc 0 b from ⟨hz.1,hz.2.le⟩)
  change z⁻¹ * (g (0+z)-g 0) < 0 at hn'
  rw [zero_add,h0,sub_zero] at hn'
  exact (mul_nonneg (inv_nonneg.mpr hz.1.le) hn).not_gt hn'

abbrev Field := ℝ → ℝ → ℝ → ℝ

def Jet (W : Field) (t x y u a b d : ℝ) : Prop :=
  HasDerivAt (fun s => W s x y) u t ∧
  HasDerivAt (fun s => W t s y) a x ∧
  HasDerivAt (fun s => W t x s) b y ∧
  ∃ g : ℝ → ℝ, (∀ z, HasDerivAt (fun s => W t (x+s) (y+s)) (g z) z) ∧
    HasDerivAt g d 0

def supersolution (W : Field) (t x y : ℝ) : Prop :=
  ∃ u a b d r s : ℝ, Jet W t x y u a b d ∧ |r| ≤ 1 ∧ |s| ≤ 1 ∧
    u + d/2 + r*a + s*b ≤ 0

def barrier (b ε : ℝ) : Field :=
  fun t x y => ε*exp (5*(b-t))*(1+x^2+y^2)

lemma barrier_jet (t x y b ε : ℝ) :
    let C := ε*exp (5*(b-t))
    Jet (barrier b ε) t x y (-5*C*(1+x^2+y^2)) (C*(2*x)) (C*(2*y)) (4*C) := by
  dsimp only
  unfold Jet barrier
  refine ⟨?_,?_,?_,fun z => ε*exp (5*(b-t))*(2*(x+z)+2*(y+z)),fun z => ?_,?_⟩
  · convert (((((hasDerivAt_id' t).const_sub b).const_mul 5).exp.const_mul ε).mul_const
      (1+x^2+y^2)) using 1
    ring
  · convert ((((hasDerivAt_id' x).pow 2).const_add 1).add_const (y^2)).const_mul
      (ε*exp (5*(b-t))) using 1
    ring
  · convert (((hasDerivAt_id' y).pow 2).const_add (1+x^2)).const_mul
      (ε*exp (5*(b-t))) using 1
    ring
  · convert (((((hasDerivAt_id' z).const_add x).pow 2).const_add 1).add
      (((hasDerivAt_id' z).const_add y).pow 2)).const_mul (ε*exp (5*(b-t))) using 1
    ring
  · convert ((((hasDerivAt_id' (0:ℝ)).const_add x).const_mul 2).add
      (((hasDerivAt_id' (0:ℝ)).const_add y).const_mul 2)).const_mul (ε*exp (5*(b-t))) using 1
    ring

lemma Jet.add {W V : Field} {t x y u a b d u' a' b' d' : ℝ}
    (j : Jet W t x y u a b d) (k : Jet V t x y u' a' b' d') :
    Jet (fun s z w => W s z w + V s z w) t x y (u+u') (a+a') (b+b') (d+d') := by
  obtain ⟨h,i,l,g,hg,dg⟩ := j
  obtain ⟨h',i',l',g',hg',dg'⟩ := k
  exact ⟨h.add h',i.add i',l.add l',g+g',fun z => (hg z).add (hg' z),dg.add dg'⟩

lemma Jet.minimum {W : Field} {t x y u a b d T : ℝ} (j : Jet W t x y u a b d)
    (ht : t < T) (hmin : ∀ s ∈ Icc t T, ∀ z w, W t x y ≤ W s z w) :
    0 ≤ u ∧ a = 0 ∧ b = 0 ∧ 0 ≤ d := by
  obtain ⟨h,i,l,g,hg,dg⟩ := j
  have m := hmin t ⟨le_rfl,ht.le⟩
  have hx : IsLocalMin (fun s => W t s y) x := Eventually.of_forall fun z => m z _
  have hy : IsLocalMin (fun s => W t x s) y := Eventually.of_forall fun w => m _ w
  exact ⟨right_min ht h (fun s hs => hmin s hs _ _),hx.hasDerivAt_eq_zero i,
    hy.hasDerivAt_eq_zero l,minimum_second hg dg (fun z => by simpa using m (x+z) (y+z))⟩

lemma no_min {W : Field} {t x y T ε : ℝ} (ht : t < T) (hε : 0 < ε)
    (h : supersolution W t x y)
    (hm : ∀ s ∈ Icc t T, ∀ z w, W t x y + barrier T ε t x y ≤
        W s z w + barrier T ε s z w) : False := by
  obtain ⟨u,a,b,d,r,s,j,hr,hs,h⟩ := h
  obtain ⟨h1,h2,h3,h4⟩ := (j.add (barrier_jet t x y T ε)).minimum ht hm
  let C := ε*exp (5*(T-t))
  have hc : 0 < C := by unfold C; positivity
  have hr' : r^2 ≤ 1 := by simpa using pow_le_one₀ (n := 2) (abs_nonneg _) hr
  have hs' : s^2 ≤ 1 := by simpa using pow_le_one₀ (n := 2) (abs_nonneg _) hs
  have h0 : 0 < 5*(1+x^2+y^2)-2-r*(2*x)-s*(2*y) := by
    nlinarith [sq_nonneg (x-r),sq_nonneg (y-s),sq_nonneg x,sq_nonneg y]
  have h5 := mul_pos hc h0
  unfold C at h5
  linarith [congrArg (r * ·) h2,congrArg (s * ·) h3]

end
end OddSpin.Heat
