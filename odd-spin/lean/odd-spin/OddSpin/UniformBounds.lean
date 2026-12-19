module
public import OddSpin.UniformMeshes

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


open Real ProbabilityTheory
variable {n k p : ℕ} {a m : ℝ}

@[fun_prop] lemma product_meas (X : Trial) {A : Type} [MeasurableSpace A]
    {w : A → ℕ → Block k} (hw : Measurable w) :
    Measurable (fun z => product X (w z)) := by
  have hx := X.measurable
  unfold product
  fun_prop

lemma product_bound (X : Trial) (w : ℕ → Block k) : |product X w| ≤ 1 :=
  prod_bounded fun _ => X.bound _

lemma site_bound (h : OneStep.Small a m) {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    valueAt a x ∈ Icc (lower n) (upper n) := by
  have hu : (∏ i, (1+a*x i)) ∈ Icc (lower n) (upper n) :=
    bounds_prod (x:=fun i => 1+a*x i) fun i => by
      constructor <;> linarith [abs_le.mp (h.scaled (hx i)),h.small]
  have hd : (∏ i, (1-a*x i)) ∈ Icc (lower n) (upper n) :=
    bounds_prod (x:=fun i => 1-a*x i) fun i => by
      constructor <;> linarith [abs_le.mp (h.scaled (hx i)),h.small]
  unfold valueAt
  constructor <;> linarith [hu.1,hu.2,hd.1,hd.2]

lemma factor_bound (h : OneStep.Small a m) {x e : ℝ} (hx : |x| ≤ 1) (he : |e| ≤ 1) :
    1+e*a*x ∈ Icc (1/2:ℝ) 2 := by
  rw [mul_assoc]
  have : |e*(a*x)| ≤ a := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (h.scaled hx)
  constructor <;> linarith [abs_le.mp this,h.small]

lemma bounded_degree (h : OneStep.Small a m) (X : Trial) (n k : ℕ) :
    |degreeValue X k a n| ≤ n*log 2 := by
  have he (r : Fin n → Bool) : siteAt X k n a r ∈ Icc (log (lower n)) (log (upper n)) := by
    refine cascade_mem X _ ?_ fun w => log_mem (lower_pos n) (site_bound h ?_)
    · unfold valueAt;fun_prop
    · intro i
      simpa only [abs_mul,abs_sign,one_mul] using product_bound X (fun j => w j i)
  have ht := convex_mem fair_nn (fair_sum n) he
  simp only [lower,upper,log_pow,log_div one_ne_zero (two_ne_zero : (2:ℝ)≠0),
    log_one,zero_sub,mul_neg] at ht
  exact abs_le.mpr ht

lemma bounded_bond (h : OneStep.Small a m) (X : Trial) {e : ℝ} (he : |e| ≤ 1) :
    bond X p a e ≤ log 2 := by
  have hm : Measurable (fun w : ℕ → Block p => log (1+e*a*product X w)) := by fun_prop
  exact (cascade_mem X (uniform p) hm (fun w => log_mem (by norm_num : (0:ℝ)<1/2)
    (factor_bound h (product_bound X w) he))).2

theorem lower_bound (hp : 1 ≤ p) (b : ℝ) (h : OneStep.Small a m) :
    BddBelow (Set.range (fun X => J X p b a)) := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨(∫ n : ℕ, -(n*log 2) ∂poissonMeasure (rate p b a)) -
    b^2/a^2*((p:ℝ)-1)*log 2,?_⟩
  rintro _ ⟨X,rfl⟩
  apply sub_le_sub
  · have hi := (poisson_first (rate p b a)).mul_const (log 2)
    have hj : Integrable (degreeValue X (p-1) a) (poissonMeasure (rate p b a)) :=
      hi.mono' (measurable_of_countable _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun n => (norm_eq_abs _).trans_le (bounded_degree h X n _))
    exact integral_mono hi.neg hj fun n => (abs_le.mp (bounded_degree h X n _)).1
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [bounded_bond (p:=p) h X (by norm_num : |(1:ℝ)| ≤ 1),
      bounded_bond (p:=p) h X (by norm_num : |(-1:ℝ)| ≤ 1)]

end
end OddSpin.Literal
