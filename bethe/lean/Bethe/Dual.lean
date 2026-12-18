module
public import Bethe.Binary

@[expose] public section
namespace Bethe
noncomputable section
open Real Finset
open scoped Classical

variable {x y c w u v : ℝ} {ρ : Dist (Bool × Bool)}

namespace Dual

def ref (c w x y Z : ℝ) (A B : Bool → ℝ) (z : Bool × Bool) :=
  mass x z.1 * mass y z.2 * W c w z * Z / (A z.1 * B z.2)

def objective (x y Z : ℝ) (A B : Bool → ℝ) :=
  mean x (fun a => log (A a)) + mean y (fun a => log (B a)) - log Z

variable {A B : Bool → ℝ} {Z : ℝ} (hc : 0 < c) (hw : 0 ≤ w) (hz : 0 < Z)
  (ha : ∀ a, 0 < A a) (hb : ∀ a, 0 < B a)
include hc hw hz ha hb

theorem identity (hr : Coupled x y ρ) :
    ρ.E (fun z => -log (ref c w x y Z A B z)) =
      objective x y Z A B - ρ.E (fun z => log (W c w z)) + h x + h y := by
  have he (z : Bool × Bool) (hp : 0 < ρ z) :
      -log (ref c w x y Z A B z) =
      log (A z.1) + log (B z.2) - log Z - log (W c w z) +
      -log (mass x z.1) + -log (mass y z.2) := by
    have h1 := hr.left_support z hp
    have h2 := hr.right_support z hp
    have h3 := W_pos hc hw z
    have h4 := ha z.1
    have h5 := hb z.2
    unfold ref
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) hz.ne',
      log_mul (by positivity) h3.ne',log_mul h1.ne' h2.ne',log_mul h4.ne' h5.ne']
    ring
  rw [ρ.support_eq he,Dist.add,Dist.add,Dist.sub,Dist.sub,Dist.add,Dist.const,
    hr.left (fun a => log (A a)),hr.right (fun a => log (B a)),
    hr.left (fun a => -log (mass x a)),hr.right (fun a => -log (mass y a))]
  rw [objective,h_eq,h_eq]

theorem bound (hr : Coupled x y ρ) (hx : UnitProb x) (hy : UnitProb y)
    (hs : ∑ z, ref c w x y Z A B z = 1) :
    edgeTerm c w x y ρ ≤ objective x y Z A B := by
  let r : Dist (Bool × Bool) :=
    ⟨ref c w x y Z A B, fun z => div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mass_nn hx _) (mass_nn hy _)) (W_pos hc hw z).le) hz.le)
      (mul_pos (ha _) (hb _)).le,hs⟩
  have hp (z) (h : 0 < ρ z) : 0 < r z := div_pos
    (mul_pos (mul_pos (mul_pos (hr.left_support z h) (hr.right_support z h)) (W_pos hc hw z)) hz)
    (mul_pos (ha _) (hb _))
  have hh := (Dist.support_cross ρ r hp).trans_eq (identity hc hw hz ha hb hr)
  unfold edgeTerm
  linarith

theorem exact_value (hr : Coupled x y ρ) (he : ∀ z, ρ z = ref c w x y Z A B z) :
    edgeTerm c w x y ρ = objective x y Z A B := by
  have hh := ρ.H_eq.trans ((ρ.eq (fun z => congrArg (fun t => -log t) (he z))).trans
    (identity hc hw hz ha hb hr))
  unfold edgeTerm;linarith

end Dual

namespace Channel

def response (c w x : ℝ) (a : Bool) := if a then plus w x else minus c w x

theorem resp_pos (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) (a : Bool) :
    0 < response c w x a := by
  cases a; exact minus_pos hc hw hx; exact plus_pos hw hx

theorem resp_mean (hc : 0 < c) (hw : 0 ≤ w) (hv : UnitProb v) (x : ℝ) :
    mean x (fun i => log (response c w v i)) = log (minus c w v) + x*shift c w v := by
  rw [shift_eq hc hw hv]
  simp [response,mean]
  ring

theorem column (c w u : ℝ) (a : Bool) :
    (∑ i, mass u i * W c w (i,a)) = response c w u a := by
  cases a <;> simp [W,response,plus,minus] <;> ring

theorem posterior (h : x*M c w u v = u*plus w v) (a : Bool) :
    mass x a * M c w u v = mass u a * response c w v a := by
  cases a
  · change (1-x)*M c w u v = (1-u)*minus c w v
    linarith only [h,split c w u v]
  exact h

theorem ref_sum (hc : 0 < c) (hw : 0 ≤ w) (hu : UnitProb u) (hv : UnitProb v)
    (h : x*M c w u v = u*plus w v) (y : ℝ) :
    ∑ z, Dual.ref c w x y (M c w u v) (response c w v) (response c w u) z = 1 := by
  have he (a i : Bool) :
      Dual.ref c w x y (M c w u v) (response c w v) (response c w u) (i,a) =
      (mass u i * W c w (i,a)) * (mass y a / response c w u a) := by
    unfold Dual.ref
    dsimp only
    have h1 := resp_pos hc hw hv i
    have h2 := resp_pos hc hw hu a
    field_simp
    linear_combination (mass y a * W c w (i,a)) * posterior h i
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [he,← Finset.sum_mul,column]
  have hx (a : Bool) : response c w u a * (mass y a / response c w u a) = mass y a :=
    mul_div_cancel₀ _ (resp_pos hc hw hu a).ne'
  simp [hx]

/-- Upper support with just the first marginal matched. This remains
valid when one of the two marginals is a point mass. -/
theorem support (hc : 0 < c) (hw : 0 ≤ w) (hu : UnitProb u) (hv : UnitProb v)
    (hx : UnitProb x) (hy : UnitProb y) (h : x*M c w u v = u*plus w v) :
    L c w x y ≤ log (minus c w v) + x*shift c w v +
      (log (minus c w u) + y*shift c w u) - log (M c w u v) := by
  refine csSup_le (values_ne c w hx hy) ?_
  rintro t ⟨ρ,hρ,rfl⟩
  have hd := Dual.bound hc hw (pos hc hw hu hv) (resp_pos hc hw hv)
    (resp_pos hc hw hu) hρ hx hy (ref_sum hc hw hu hv h y)
  rwa [Dual.objective,resp_mean hc hw hv,resp_mean hc hw hu] at hd

end Channel
end
end Bethe
