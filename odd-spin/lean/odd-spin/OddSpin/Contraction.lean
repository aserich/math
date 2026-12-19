module

public import OddSpin.NormalComponent

@[expose] public section
open MeasureTheory Filter Set
namespace OddSpin.Moment
noncomputable section

/-!
# A finite-parameter contraction criterion

The Poisson comparison and the operator estimate play different roles.
The former is needed only in replica orders two and four. The latter
controls all higher orders, in a norm with no positive lower bound
on the coordinate weights.
-/

variable {H : Space} {x z : Box H} {p : ℕ} {a c q m Q T δ ρ ε : ℝ}

def leading (h v : Box H)
    (f : ℝ → Replica.Tr → ℝ) (g : ℝ → Replica.Qu → ℝ) :=
  ∫ t, Replica.form (f t) (g t) (pair h) (pair v) ∂Replica.unit

/-- The linear response estimate, for a particular chord and direction v.
The order of the arguments is the base y, endpoint z, test v. -/
def ResponseAlong (a c ε : ℝ) (R : Box H → Box H) (y z v : Box H)
    (f : ℝ → Replica.Tr → ℝ) (g : ℝ → Replica.Qu → ℝ) :=
  |dot a (R z - R y) v - c * leading (z-y) v f g| ≤ ε * size a (z-y) * size a v

lemma leading_bound (ha : a ∈ Ioo (0:ℝ) 1) (hp : 3 ≤ p) (hq : q ∈ Icc (0:ℝ) 1)
    (hm : m ∈ Ioo (0:ℝ) 1) (hQ : |Q| ≤ 1) (hT : |T| ≤ 1) (hqt : 0 ≤ 1-2*Q+T)
    (hd : 0 ≤ δ) (hr : 0 ≤ ρ)
    (hx : Cube x) (hz : Cube z) (hn : Near x m q δ) (ho : Near z m q δ)
    (hz' : ∫ t in m..1, pair (x-z) t = 0)
    {f : ℝ → Replica.Tr → ℝ} {g : ℝ → Replica.Qu → ℝ}
    (ht : ∀ᵐ t ∂Replica.unit, Tests m Q T ρ (f t) (g t)) :
    leading (x^(p-1)-z^(p-1)) (x-z) f g ≤ cost p q Q T δ ρ * sq a (x-z) := by
  unfold leading
  by_cases hi : Integrable (fun t => Replica.form (f t) (g t)
      (pair (x^(p-1)-z^(p-1))) (pair (x-z))) Replica.unit
  · refine (integral_mono_ae hi (integrable_const (cost p q Q T δ ρ * sq a (x-z))) ?_).trans
      (by simp)
    filter_upwards [ht] with t ht'
    exact pair_cost ha hp hq hm hQ hT hqt hd hr hx hz hn ho hz' ht'
  · rw [integral_undef hi]
    exact mul_nonneg (cost_nn hp hq.1 hqt hd hr) (sq_nonneg' _ _)

lemma error_bound (ha : a ∈ Ioo (0:ℝ) 1) (hx : Cube x) (hz : Cube z)
    (he : 0 ≤ ε) (p : ℕ) :
    ε * size a (x^(p-1)-z^(p-1)) * size a (x-z) ≤ ε * p * sq a (x-z) := by
  have h₁ := power_size ha hx hz (p-1)
  have h₂ : ((p-1:ℕ):ℝ) ≤ (p:ℝ) := by exact_mod_cast Nat.sub_le p 1
  have h₃ : 0 ≤ size a (x-z) := Real.sqrt_nonneg _
  calc
    _ ≤ ε * ((p:ℝ)*size a (x-z)) * size a (x-z) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (h₁.trans (mul_le_mul_of_nonneg_right h₂ h₃)) he) h₃
    _ = _ := by rw [← size_sq]; ring

def factor (p : ℕ) (c q Q T δ ρ ε : ℝ) :=
  c * cost p q Q T δ ρ + ε * p

theorem exact_projection (F : Branches H) (ha : a ∈ Ioo (0:ℝ) 1)
    (hp : 3 ≤ p) (hc : 0 ≤ c) (hq : q ∈ Icc (0:ℝ) 1) (hm : m ∈ Ioo (0:ℝ) 1)
    (hQ : |Q| ≤ 1) (hT : |T| ≤ 1) (hqt : 0 ≤ 1-2*Q+T)
    (hd : 0 ≤ δ) (hr : 0 ≤ ρ) (he : 0 ≤ ε)
    (hx : Cube x) (hn : Near x m q δ)
    {R : Box H → Box H}
    (hR : Cube (R (x^(p-1)))) (hZ : Cube (R ((proj F m x)^(p-1))))
    (hfix : Same (R (x^(p-1))) x)
    (hpre : OneLevel F m (R ((proj F m x)^(p-1))))
    {f : ℝ → Replica.Tr → ℝ} {g : ℝ → Replica.Qu → ℝ}
    (ht : ∀ᵐ t ∂Replica.unit, Tests m Q T ρ (f t) (g t))
    (hop : ResponseAlong a c ε R ((proj F m x)^(p-1)) (x^(p-1)) (x-proj F m x) f g)
    (hsmall : factor p c q Q T δ ρ ε < 1) :
    Same x (proj F m x) := by
  have hz := proj_cube F m hx
  have h₀ := normal_id ha hx hz hR hZ hfix (proj_normal F hx (proj_level F m x))
    (proj_normal F hx hpre)
  have hu := leading_bound ha hp hq hm hQ hT hqt hd hr hx hz hn
    (near_proj F hm hx hd hn) (centered F hm hx) ht
  have h₁ := (abs_le.mp hop).2
  rw [← h₀] at h₁
  have h₂ := error_bound ha hx hz he p
  apply ae_eq_of_zero ha hx hz
  by_contra hn'
  have h₃ := (sq_nonneg' _ _).lt_of_ne (Ne.symm hn')
  have h₄ := mul_lt_mul_of_pos_right hsmall h₃
  unfold factor at h₄
  linarith only [h₁,h₂,h₄,mul_le_mul_of_nonneg_left hu hc]

end
end OddSpin.Moment
