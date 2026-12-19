module

public import OddSpin.ChooseTilt

@[expose] public section

open MeasureTheory
namespace OddSpin.OneStep
open Twist
noncomputable section

/-!
# Products at a parity interaction

Given the seeds, the only remaining random input of each draw is a
binary sign. Its mean is the bias. Products of independent signs have
bias equal to the product of the biases, so the entire group can be
treated as one draw. A quenched fair coupling flips that bias.
-/

def mix (t u v : ℝ) := ((1+t)*u + (1-t)*v)/2

lemma mix_lo {t u v c : ℝ} (ht : |t| ≤ 1) (hu : c ≤ u) (hv : c ≤ v) :
    c ≤ mix t u v := by
  unfold mix
  have h := abs_le.mp ht
  nlinarith [mul_nonneg (show 0 ≤ 1+t by linarith) (sub_nonneg.mpr hu),
    mul_nonneg (show 0 ≤ 1-t by linarith) (sub_nonneg.mpr hv)]

lemma mix_hi {t u v c : ℝ} (ht : |t| ≤ 1) (hu : u ≤ c) (hv : v ≤ c) :
    mix t u v ≤ c := by
  unfold mix
  have h := abs_le.mp ht
  nlinarith [mul_nonneg (show 0 ≤ 1+t by linarith) (sub_nonneg.mpr hu),
    mul_nonneg (show 0 ≤ 1-t by linarith) (sub_nonneg.mpr hv)]

lemma mix_mul (t r u v : ℝ) :
    mix t (mix r u v) (mix r v u) = mix (t*r) u v := by unfold mix; ring

lemma mix_const (t u : ℝ) : mix t u u = u := by unfold mix; ring

lemma mix_sign (t u v : ℝ) : mix (-t) u v = mix t v u := by unfold mix; ring

@[fun_prop] lemma meas_mix {A : Type*} [MeasurableSpace A] {t u v : A → ℝ}
    (ht : Measurable t) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x => mix (t x) (u x) (v x)) := by unfold mix; fun_prop

def sign : Bool → ℝ
  | false => 1
  | true => -1

@[simp] lemma abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]

/-- Probability of the sign vector under independent binary draws. -/
def weight {k : ℕ} (x : Fin k → ℝ) (b : Fin k → Bool) : ℝ :=
  ∏ i, (1+sign (b i)*x i)/2

def fair (k : ℕ) (b : Fin k → Bool) := weight 0 b

variable {k : ℕ}

lemma weight_nn {x : Fin k → ℝ} (h : ∀ i, |x i| ≤ 1) (b : Fin k → Bool) :
    0 ≤ weight x b := by
  refine Finset.prod_nonneg fun i _ => div_nonneg ?_ (by norm_num)
  have h' : |sign (b i)*x i| ≤ 1 := by simpa [abs_mul] using h i
  linarith [(abs_le.mp h').1]

lemma fair_nn (b : Fin k → Bool) : 0 ≤ fair k b := weight_nn (by simp) b

lemma weight_sum (x : Fin k → ℝ) : ∑ b, weight x b = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun i b => (1+sign b*x i)/2)]
  exact Finset.prod_eq_one fun i _ => by simp [sign]; ring

lemma fair_sum (k : ℕ) : ∑ b, fair k b = 1 := weight_sum 0

/-- Averaging the disorder signs before the logarithm removes every bias. -/
lemma debias (x : Fin k → ℝ) (b : Fin k → Bool) :
    ∑ e, fair k e * weight (fun i => sign (e i)*x i) b = fair k b := by
  simp only [fair,weight, ← Finset.prod_mul_distrib, Pi.zero_apply]
  rw [← Fintype.prod_sum (fun i e =>
    ((1+sign e*0)/2) * ((1+sign (b i)*(sign e*x i))/2))]
  exact Finset.prod_congr rfl fun i _ => by simp [sign]; ring

/-- Even and odd parts of a test see, respectively, mass one and the
product of the k conditional biases. This includes the empty product. -/
lemma product_sign (x : Fin k → ℝ) :
    ∑ b, weight x b * ∏ i, sign (b i) = ∏ i, x i := by
  simp only [weight, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => (1+sign b*x i)/2 * sign b)]
  exact Finset.prod_congr rfl fun i _ => by simp [sign]; ring

lemma product_mix (x : Fin k → ℝ) (u v : ℝ) :
    ∑ b, weight x b * mix (∏ i, sign (b i)) u v = mix (∏ i, x i) u v := by
  have h (b : Fin k → Bool) :
      weight x b * mix (∏ i, sign (b i)) u v =
      weight x b * ((u+v)/2) + weight x b * (∏ i, sign (b i)) * ((u-v)/2) := by
    unfold mix
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, weight_sum, product_sign]
  unfold mix
  ring

lemma prod_bounded {x : Fin k → ℝ} (h : ∀ i, |x i| ≤ 1) : |∏ i, x i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => h i

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
variable (X : Base Ω S) (t : Tilt Ω S)

def group (k : ℕ) : Base (Fin k → Ω) (Fin k → S) where
  outer := Measure.pi (fun _ => X.outer)
  inner := Measure.pi (fun _ => X.inner)
  spin w s := ∏ i, X.spin (w i) (s i)
  meas := by
    change Measurable (fun p : (Fin k → Ω) × (Fin k → S) => ∏ i, X.spin (p.1 i) (p.2 i))
    fun_prop
  bound w s := prod_bounded (fun _ => X.bound _ _)

def grouped (k : ℕ) : Tilt (Fin k → Ω) (Fin k → S) where
  bias w s := ∏ i, t.bias (w i) (s i)
  meas := by
    change Measurable (fun p : (Fin k → Ω) × (Fin k → S) => ∏ i, t.bias (p.1 i) (p.2 i))
    fun_prop
  bound w s := prod_bounded (fun _ => t.bound _ _)

lemma grouped_zero (hk : 0 < k) : grouped (0 : Tilt Ω S) k = 0 := by
  suffices (fun (w : Fin k → Ω) (s : Fin k → S) =>
      ∏ i, (0 : Tilt Ω S).bias (w i) (s i)) = fun _ _ => (0:ℝ) by
    unfold grouped
    congr 1
  simp [zero_pow hk.ne']

def allGood (κ : ℝ) (k : ℕ) := {w : Fin k → Ω | ∀ i, w i ∈ good X κ}

lemma allGood_meas (κ : ℝ) (k : ℕ) : MeasurableSet (allGood X κ k) := by
  simp only [allGood, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (good_meas X κ).preimage (measurable_pi_apply i)

lemma allGood_prob (κ : ℝ) (k : ℕ) :
    (group X k).outer.real (allGood X κ k) = (X.outer.real (good X κ))^k := by
  have eq : allGood X κ k = Set.univ.pi (fun _ => good X κ) := by
    ext w; simp [allGood, Set.mem_pi]
  simp [eq, group,Measure.real,Measure.pi_pi]

lemma grouped_moment {κ : ℝ} {v : Vec} (ht : Targeted X t κ v)
    {w : Fin k → Ω} (hw : w ∈ allGood X κ k) (i : Fin 3) :
    oddMom (group X k) (grouped t k) (2*i.val+1) w = v i ^ k := by
  simp only [oddMom, group, grouped, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod
    (fun j s => t.bias (w j) s * X.spin (w j) s ^ (2*i.val+1))]
  have he (j : Fin k) := ht.onGood (w j) (hw j) i
  unfold oddMom at he
  simp [he]

lemma grouped_bad {κ : ℝ} {v : Vec} (ht : Targeted X t κ v)
    {w : Fin k → Ω} (hw : w ∉ allGood X κ k) (s : Fin k → S) :
    (grouped t k).bias w s = 0 := by
  change ¬∀ i, w i ∈ good X κ at hw
  obtain ⟨i,hi⟩ := not_forall.mp hw
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ht.offGood _ hi _)

end
end OddSpin.OneStep
