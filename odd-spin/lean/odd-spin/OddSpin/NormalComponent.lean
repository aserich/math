module

public import OddSpin.Cut

@[expose] public section
open MeasureTheory Filter Set
namespace OddSpin.Moment
noncomputable section

/-!
# The relative estimate behind Proposition 12.3

All errors, including the error in linearizing the power below the split,
multiply the squared norm of the residual. This is essential for the
exact projection conclusion.
-/

def slope (p : ℕ) (q : ℝ) := ((p:ℝ)-1)*q^(p-2)
def rem (p : ℕ) (δ : ℝ) := ((p:ℝ)-1)*(p-2)*δ

lemma slope_nn {p : ℕ} (hp : 3 ≤ p) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ slope p q := by
  unfold slope
  have : (3:ℝ) ≤ p := by exact_mod_cast hp
  exact mul_nonneg (by linarith) (by positivity)

lemma rem_nn {p : ℕ} (hp : 3 ≤ p) {δ : ℝ} (hd : 0 ≤ δ) : 0 ≤ rem p δ := by
  unfold rem
  have : (3:ℝ) ≤ p := by exact_mod_cast hp
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hd

variable {H : Space} {x z : Box H} {m q δ ρ a Q T : ℝ} {p : ℕ}

theorem linearize (hp : 3 ≤ p) (hq : q ∈ Icc (0:ℝ) 1)
    (hx : Cube x) (hz : Cube z) (hn : Near x m q δ) (ho : Near z m q δ) :
    ∀ᵐ t ∂Replica.unit, |pair (x^(p-1)-z^(p-1)) t -
      slope p q * Replica.upper m (pair (x-z)) t| ≤ rem p δ * |pair (x-z) t| := by
  filter_upwards [hn,ho] with t ht hs
  exact Replica.pair_secant (hx.pair_bd _) (hz.pair_bd _) ((abs_of_nonneg hq.1).trans_le hq.2)
    ht hs hp

def segment (x z : Box H) (t : ℝ) : Box H := fun i j => z i j + t*(x i j - z i j)

lemma segment_cube (hx : Cube x) (hz : Cube z) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Cube (segment x z t) where
  meas i := (hz.meas i).add (measurable_const.mul ((hx.meas i).sub (hz.meas i)))
  bd i j := by
    simpa only [sub_zero,segment] using
      Replica.blend_close (x := x i j) (y := z i j) (q := 0) (δ := 1) ht
        (by simpa using hx.bd i j) (by simpa using hz.bd i j)

lemma segment_near (hp : 3 ≤ p) (hq : q ∈ Icc (0:ℝ) 1)
    (hx : Cube x) (hz : Cube z) (hn : Near x m q δ) (ho : Near z m q δ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Near (segment (x^(p-1)) (z^(p-1)) t) m (q^(p-1)) (((p:ℝ)-1)*δ) := by
  filter_upwards [hn,ho] with w hw hv
  have hb : |Replica.plateau m q w| ≤ 1 := by
    unfold Replica.plateau
    split
    · exact (abs_of_nonneg hq.1).trans_le hq.2
    · simp
  have he : (Replica.plateau m q w)^(p-1) = Replica.plateau m (q^(p-1)) w := by
    unfold Replica.plateau; split
    · rfl
    · exact zero_pow (by omega)
  have h₁ := (Replica.pow_lip (hx.pair_bd w) hb (p-1)).trans
    (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))
  have h₂ := (Replica.pow_lip (hz.pair_bd w) hb (p-1)).trans
    (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))
  rw [he,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] at h₁ h₂
  exact Replica.blend_close ht h₁ h₂

structure Tests (m Q T ρ : ℝ) (f : Replica.Tr → ℝ) (g : Replica.Qu → ℝ) : Prop where
  mf : Measurable f
  mg : Measurable g
  bf : ∀ᵐ w ∂Replica.μ₃, |f w| ≤ 1
  bg : ∀ᵐ w ∂Replica.μ₄, |g w| ≤ 1
  ef : ∀ᵐ w ∂Replica.μ₃, |f w-Replica.ref3 m Q w| ≤ ρ
  eg : ∀ᵐ w ∂Replica.μ₄, m < w.1.1 → |g w-Replica.ref4 m Q T w| ≤ ρ

def cost (p : ℕ) (q Q T δ ρ : ℝ) :=
  slope p q*(1-2*Q+T) + 8*(rem p δ+slope p q*ρ)

lemma cost_nn (hp : 3 ≤ p) (hq : 0 ≤ q) (hqt : 0 ≤ 1-2*Q+T)
    (hd : 0 ≤ δ) (hr : 0 ≤ ρ) :
    0 ≤ cost p q Q T δ ρ := by
  have hk := slope_nn hp hq
  exact add_nonneg (mul_nonneg hk hqt) (mul_nonneg (by norm_num)
    (add_nonneg (rem_nn hp hd) (mul_nonneg hk hr)))

lemma pair_cost (ha : a ∈ Ioo (0:ℝ) 1) (hp : 3 ≤ p) (hq : q ∈ Icc (0:ℝ) 1)
    (hm : m ∈ Ioo (0:ℝ) 1) (hQ : |Q| ≤ 1) (hT : |T| ≤ 1) (hqt : 0 ≤ 1-2*Q+T)
    (hd : 0 ≤ δ) (hr : 0 ≤ ρ)
    (hx : Cube x) (hz : Cube z) (hn : Near x m q δ) (ho : Near z m q δ)
    (hz' : ∫ t in m..1, pair (x-z) t = 0)
    {f : Replica.Tr → ℝ} {g : Replica.Qu → ℝ} (ht : Tests m Q T ρ f g) :
    Replica.form f g (pair (x^(p-1)-z^(p-1))) (pair (x-z)) ≤
      cost p q Q T δ ρ * sq a (x-z) := by
  have hk := slope_nn hp hq.1
  have he := rem_nn hp hd
  have hv := hx.sub hz
  have h₁ := Replica.perturbed hm.1.le hm.2.le hQ hT hv.pair_meas hv.pair_bd
    (((hx.pow _).sub (hz.pow _)).pair_meas) hz' ht.mf ht.mg ht.bf ht.bg
    hk hr he (linearize hp hq hx hz hn ho) ht.ef ht.eg
  have h₂ := pair_le ha hv
  have h₃ := (Replica.upper_bound hv.pair_meas hv.pair_bd m).trans h₂
  have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hk hqt)
  have h₅ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by norm_num : (0:ℝ) ≤ 8)
    (add_nonneg he (mul_nonneg hk hr)))
  unfold cost
  linarith only [h₄,h₅,(abs_le.mp h₁).2]

end
end OddSpin.Moment
