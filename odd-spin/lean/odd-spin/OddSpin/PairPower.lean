module

public import OddSpin.EdgeIntegral

@[expose] public section
open MeasureTheory
namespace OddSpin.OneStep
open Twist
noncomputable section

/-!
# Two distinguished clauses

The other clauses enter through their conditional mean z in [-1,1].
Here e and f are the two independent coupling signs. The four choices
are kept separate until after the power integral has been evaluated.
-/

variable {a m z : ℝ}

def two (m z x y t r : ℝ) :=
  mix t (mix r ((1+perturb z x y)^m) ((1+perturb z x (-y))^m))
        (mix r ((1+perturb z (-x) y)^m) ((1+perturb z (-x) (-y))^m))

lemma two_bounds (h : Small a m) {x y t r : ℝ}
    (hz : |z| ≤ 1) (hx : |x| ≤ a) (hy : |y| ≤ a) (ht : |t| ≤ 1) (hr : |r| ≤ 1) :
    two m z x y t r ∈ Set.Icc (1/2 : ℝ) 2 := by
  have he {v w : ℝ} (hv : |v| ≤ a) (hw : |w| ≤ a) :
      (1+perturb z v w)^m ∈ Set.Icc (1/2 : ℝ) 2 := by
    apply power_mem (by norm_num) (by norm_num) (by norm_num) h.interior.le h.below.le
    have hh := abs_le.mp (perturb_bound hz hv hw h.le_one)
    constructor <;> linarith [h.small]
  have hn : |-x| ≤ a := by rwa [abs_neg]
  have hn' : |-y| ≤ a := by rwa [abs_neg]
  exact mix_mem ht (mix_mem hr (he hx hy) (he hx hn')) (mix_mem hr (he hn hy) (he hn hn'))

lemma two_cross (m z x y t r : ℝ) :
    cross (two m z x y t r) (two m z x y t (-r))
      (two m z x y (-t) r) (two m z x y (-t) (-r)) = t*r*projected m z x y := by
  unfold two projected cross mix
  ring

lemma two_avg (m z x y t r : ℝ) :
    avg4 (two m z x y t r) (two m z x y t (-r))
      (two m z x y (-t) r) (two m z x y (-t) (-r)) = two m z x y 0 0 := by
  unfold two avg4 mix
  ring

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
variable (X : Base Ω S) (t : Tilt Ω S)

def pairIntegrand (a m z e f : ℝ) (i j : Ω) (s : S × S) :=
  two m z (a*X.spin i s.1) (a*X.spin j s.2) (e*t.bias i s.1) (f*t.bias j s.2)

def pairPower (a m e f : ℝ) (i j : Ω) (z : ℝ) :=
  ∫ s, pairIntegrand X t a m z e f i j s ∂(X.inner.prod X.inner)

@[fun_prop] lemma pairPower_meas {A : Type*} [MeasurableSpace A] (a m e f : ℝ)
    {i j : A → Ω} {z : A → ℝ} (hi : Measurable i) (hj : Measurable j)
    (hz : Measurable z) : Measurable (fun x => pairPower X t a m e f (i x) (j x) (z x)) := by
  unfold pairPower
  apply meas_int
  unfold pairIntegrand two perturb
  fun_prop

lemma sign_bias {e r : ℝ} (he : |e| ≤ 1) (hr : |r| ≤ 1) :
    |e*r| ≤ 1 := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) he).trans hr

lemma pairIntegrand_mem (h : Small a m) (hz : |z| ≤ 1) {e f : ℝ}
    (he : |e| ≤ 1) (hf : |f| ≤ 1) (i j : Ω) (s : S × S) :
    pairIntegrand X t a m z e f i j s ∈ Set.Icc (1/2 : ℝ) 2 :=
  two_bounds h hz (h.scaled (X.bound i _)) (h.scaled (X.bound j _))
    (sign_bias he (t.bound _ _)) (sign_bias hf (t.bound _ _))

lemma pairPower_mem (h : Small a m) (hz : |z| ≤ 1) {e f : ℝ}
    (he : |e| ≤ 1) (hf : |f| ≤ 1) (i j : Ω) :
    pairPower X t a m e f i j z ∈ Set.Icc (1/2 : ℝ) 2 := by
  apply int_mem
  · unfold pairIntegrand two perturb
    fun_prop
  · exact pairIntegrand_mem X t h hz he hf i j

lemma pairIntegrand_int (h : Small a m) (hz : |z| ≤ 1) {e f : ℝ}
    (he : |e| ≤ 1) (hf : |f| ≤ 1) (i j : Ω) :
    Integrable (pairIntegrand X t a m z e f i j) (X.inner.prod X.inner) :=
  int_between (by unfold pairIntegrand two perturb; fun_prop) (pairIntegrand_mem X t h hz he hf i j)

lemma pairPower_avg (h : Small a m) (hz : |z| ≤ 1) (i j : Ω) :
    avg4 (pairPower X t a m 1 1 i j z) (pairPower X t a m 1 (-1) i j z)
      (pairPower X t a m (-1) 1 i j z) (pairPower X t a m (-1) (-1) i j z) =
    pairPower X 0 a m 1 1 i j z := by
  have hi := fun {e f : ℝ} (he : |e| ≤ 1) (hf : |f| ≤ 1) =>
    pairIntegrand_int X t h hz he hf i j
  have hp : |(1:ℝ)| ≤ 1 := by norm_num
  have hn : |(-1:ℝ)| ≤ 1 := by norm_num
  unfold pairPower
  rw [← integral_avg4 (hi hp hp) (hi hp hn) (hi hn hp) (hi hn hn)]
  simp only [pairIntegrand, one_mul, neg_one_mul, two_avg, Tilt.zero_bias]

lemma pairPower_cross (h : Small a m) (hz : |z| ≤ 1) (i j : Ω) :
    cross (pairPower X t a m 1 1 i j z) (pairPower X t a m 1 (-1) i j z)
      (pairPower X t a m (-1) 1 i j z) (pairPower X t a m (-1) (-1) i j z) =
    ∫ s, t.bias i s.1 * t.bias j s.2 *
      projected m z (a*X.spin i s.1) (a*X.spin j s.2) ∂(X.inner.prod X.inner) := by
  have hi := fun {e f : ℝ} (he : |e| ≤ 1) (hf : |f| ≤ 1) =>
    pairIntegrand_int X t h hz he hf i j
  have hp : |(1:ℝ)| ≤ 1 := by norm_num
  have hn : |(-1:ℝ)| ≤ 1 := by norm_num
  unfold pairPower
  rw [← integral_cross (hi hp hp) (hi hp hn) (hi hn hp) (hi hn hn)]
  simp only [pairIntegrand, one_mul, neg_one_mul, two_cross]

lemma projected_int (h : Small a m) (hz : |z| ≤ 1) (i j : Ω) :
    Integrable (fun s : S × S => t.bias i s.1 * t.bias j s.2 *
      projected m z (a*X.spin i s.1) (a*X.spin j s.2)) (X.inner.prod X.inner) := by
  have hi := fun {e f : ℝ} (he : |e| ≤ 1) (hf : |f| ≤ 1) =>
    pairIntegrand_int X t h hz he hf i j
  have hp : |(1:ℝ)| ≤ 1 := by norm_num
  have hn : |(-1:ℝ)| ≤ 1 := by norm_num
  have ht := ((((hi hp hp).sub (hi hp hn)).sub (hi hn hp)).add (hi hn hn)).div_const (4:ℝ)
  simp only [← two_cross]
  simpa only [Pi.sub_def, Pi.add_def, pairIntegrand, one_mul, neg_one_mul, cross] using ht

end
end OddSpin.OneStep
