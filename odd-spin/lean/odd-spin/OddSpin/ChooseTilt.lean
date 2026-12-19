module

public import OddSpin.RootLaw

@[expose] public section
open MeasureTheory Matrix
namespace OddSpin.OneStep
open Twist
noncomputable section

/-!
# Realising the three prescribed moments

The inverse is used only on the closed event where the Gram matrix
has lower bound κ. All coefficients are measurable functions of the
root. We take a common amplitude min(1,κ/8).
-/

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

def power (x : ℝ) (i : Fin 3) : ℝ := x^(2*i.val+1)
def evaluate (v : Vec) (x : ℝ) : ℝ := ∑ i, v i * power x i
def target (p : ℕ) (m u a : ℝ) : Vec := ![first p m u a, -u, 0]
def amplitude (κ : ℝ) := min 1 (κ/8)

lemma amp_pos {κ : ℝ} (hκ : 0 < κ) : 0 < amplitude κ :=
  lt_min one_pos (by positivity)
lemma amp_le (κ : ℝ) : amplitude κ ≤ 1 := min_le_left _ _

lemma target_small (p : ℕ) {m a κ : ℝ} (hκ : 0 < κ)
    (hm : 0 < m) (hm' : m < 1) (ha : 0 < a) (ha' : a ≤ 1) :
    energy (target p m (amplitude κ) a) ≤ κ^2 / 32 := by
  have hu := amp_pos hκ
  have hu' : amplitude κ ≤ κ/8 := min_le_right _ _
  obtain ⟨hs,hs'⟩ := scale_bound hm hm' p
  have h₁ : first p m (amplitude κ) a ≤ amplitude κ := by
    apply (mul_le_of_le_one_right (mul_nonneg hu.le hs.le)
      (Real.rpow_le_one ha.le ha' (by positivity : 0 ≤ (2 : ℝ) / p))).trans
    exact mul_le_of_le_one_right hu.le hs'
  have h₂ : 0 ≤ first p m (amplitude κ) a := by unfold first; positivity
  simp [energy, target, Fin.sum_univ_succ]
  nlinarith [pow_le_pow_left₀ h₂ h₁ 2, pow_le_pow_left₀ hu.le hu' 2]

lemma eval_bound {κ x : ℝ} {A : Mat} {v : Vec} (hκ : 0 < κ)
    (hA : strong κ A) (hv : energy v ≤ κ^2/32) (hx : |x| ≤ 1) :
    |evaluate (coeff A v) x| ≤ 1/2 := by
  have h₁ : energy (coeff A v) ≤ 1/32 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hκ)
    linarith [coeff_energy hκ hA v]
  have h₂ : energy (power x) ≤ 3 := by
    unfold energy
    calc
      _ ≤ ∑ _ : Fin 3, (1:ℝ) := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs, power, abs_pow]
        exact pow_le_one₀ (by positivity) (pow_le_one₀ (abs_nonneg _) hx)
      _ = _ := by simp
  have h₃ : (evaluate (coeff A v) x)^2 ≤ energy (coeff A v) * energy (power x) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  nlinarith [mul_le_mul h₁ h₂ (energy_nonneg _) (by norm_num),sq_abs (evaluate (coeff A v) x)]

variable (X : Base Ω S)

open Classical in
def biasFn (κ : ℝ) (v : Vec) (w : Ω) (s : S) :=
  if w ∈ good X κ then evaluate (coeff (gram X w) v) (X.spin w s) else 0

lemma biasFn_meas (κ : ℝ) (v : Vec) : Measurable (Function.uncurry (biasFn X κ v)) := by
  classical
  change Measurable (fun p : Ω × S => biasFn X κ v p.1 p.2)
  simp only [biasFn, evaluate, power]
  apply Measurable.ite ((good_meas X κ).preimage measurable_fst) _ measurable_const
  refine Finset.measurable_sum _ fun i _ => Measurable.mul ?_ (by fun_prop)
  exact (coeff_meas v i).comp ((gram_meas X).comp measurable_fst)

lemma biasFn_bound {κ : ℝ} {v : Vec} (hκ : 0 < κ) (hv : energy v ≤ κ^2/32) (w : Ω) (s : S) :
    |biasFn X κ v w s| ≤ 1/2 := by
  unfold biasFn
  split
  · exact eval_bound hκ (by assumption) hv (X.bound w s)
  · norm_num

def tilt {κ : ℝ} {v : Vec} (hκ : 0 < κ) (hv : energy v ≤ κ^2/32) : Tilt Ω S where
  bias := biasFn X κ v
  meas := biasFn_meas X κ v
  bound w s := (biasFn_bound X hκ hv w s).trans (by norm_num)

lemma gram_moment (w : Ω) (v : Vec) (i : Fin 3) :
    (∫ s, evaluate v (X.spin w s) * X.spin w s^(2*i.val+1) ∂X.inner)
    = (Matrix.of (gram X w) *ᵥ v) i := by
  have he (s : S) :
      evaluate v (X.spin w s) * X.spin w s^(2*i.val+1)
      = ∑ j, X.spin w s^(2*(i.val+j.val+1)) * v j := by
    unfold evaluate
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [power, mul_assoc, ← pow_add, mul_comm (v j)]
    congr 2
    omega
  simp_rw [he]
  rw [integral_finsetSum]
  · simp only [integral_mul_const, mulVec, dotProduct, of_apply, gram, mom]
  · intro j _
    apply Integrable.mul_const
    refine int_bdd (by fun_prop) (C := 1) fun s => ?_
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (X.bound w s)

lemma tilt_moment {κ : ℝ} {v : Vec} (hκ : 0 < κ) (hv : energy v ≤ κ^2/32)
    {w : Ω} (hw : w ∈ good X κ) (i : Fin 3) :
    oddMom X (tilt X hκ hv) (2*i.val+1) w = v i := by
  simp only [oddMom, tilt, biasFn, ite_eq_left hw]
  rw [gram_moment, coeff_solve hκ hw v]

/-- Conditions a perturbation must meet at every good root. -/
structure Targeted (t : Tilt Ω S) (κ : ℝ) (v : Vec) : Prop where
  onGood : ∀ w ∈ good X κ, ∀ i : Fin 3, oddMom X t (2*i.val+1) w = v i
  offGood : ∀ w ∉ good X κ, ∀ s, t.bias w s = 0
  small : ∀ w s, |t.bias w s| ≤ 1/2

theorem choose_tilt (p : ℕ) {m a κ : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hm' : m < 1)
    (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ t, Targeted X t κ (target p m (amplitude κ) a) := by
  have hv := target_small p hκ hm hm' ha ha'
  exact ⟨tilt X hκ hv, fun _ hw i => tilt_moment X hκ hv hw i,
    fun w hw s => by simp [tilt, biasFn, hw], biasFn_bound X hκ hv⟩

end
end OddSpin.OneStep
