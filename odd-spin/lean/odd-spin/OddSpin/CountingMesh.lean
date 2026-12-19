module
public import OddSpin.Factorization

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! # The unnormalized finite-level functional

Use independent positive-level marks and the multilinear extension
of the signed interaction. There are two independent Poisson means.
This is the deterministic recursion, after applying the usual cascade
averaging identity to the Ruelle weights. -/

open Real ProbabilityTheory
variable {n k p : ℕ} {a b d β : ℝ}

lemma signs_shift (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    signs (fun e => c + f e) = c + signs f := by
  simp only [signs,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,fair_sum,one_mul]

lemma signs_sum (g : Bool → ℝ) (n : ℕ) :
    signs (fun e : Fin n → Bool => ∑ i, g (e i)) = n*((g false + g true)/2) := by
  induction n with
  | zero => simp [signs]
  | succ n ih =>
    rw [signs_push]
    simp only [Fin.sum_univ_succ,push_head,push_tail,signs_shift,ih,Nat.cast_succ]
    ring

namespace PositiveTrial

def factors (X : PositiveTrial) {k : ℕ} (u : ℕ → Block k) :=
  ∏ i, X.spin (fun r => u r.val i)

lemma factors_tail (X : PositiveTrial) {k : ℕ} (t : Block k) (u : ℕ → Block k) :
    product X.trial (join t u) = X.factors u := rfl

lemma abs_factors (X : PositiveTrial) {k : ℕ} (u : ℕ → Block k) : |X.factors u| ≤ 1 :=
  product_bound X.trial (join 0 u)

@[fun_prop] lemma factors_meas (X : PositiveTrial) {k : ℕ} {A : Type} [MeasurableSpace A]
    {u : A → ℕ → Block k} (h : Measurable u) : Measurable (fun z => X.factors (u z)) := by
  have hx := X.measurable
  unfold factors
  fun_prop

lemma positive (X : PositiveTrial) : ∀ t ∈ X.levels, 0 < t :=
  fun _ ht => (List.pairwise_cons.mp X.ordered).1 _ (List.mem_append_left _ ht)

def spinAverage (β : ℝ) (x : Fin n → ℝ) :=
  ((∏ i, (cosh β + sinh β*x i)) + ∏ i, (cosh β - sinh β*x i))/2

def site (X : PositiveTrial) (k : ℕ) (β : ℝ) (n : ℕ) :=
  signs (fun e : Fin n → Bool => roll (Measure.pi (fun _ : Fin n => uniform k))
    X.levels (fun z => log (spinAverage β fun i => sign (e i)*X.factors (fun j => z j i))))

def edges (X : PositiveTrial) (p : ℕ) (β : ℝ) (n : ℕ) :=
  signs (fun e : Fin n → Bool => roll (Measure.pi (fun _ : Fin n => uniform p))
    X.levels (fun z => ∑ i, log (cosh β + sinh β*(sign (e i)*X.factors (fun j => z j i)))))

def functional (X : PositiveTrial) (p : ℕ) (d β : ℝ) :=
  log 2 + (∫ n, X.site (p-1) β n ∂poissonMeasure ((p:ℝ)*d).toNNReal) -
    (∫ n, X.edges p β n ∂poissonMeasure ((↑(p-1:ℕ):ℝ)*d).toNNReal)

lemma bond_eq (X : PositiveTrial) (p : ℕ) (a e : ℝ) :
    bond X.trial p a e =
      roll (uniform p) X.levels (fun u => log (1+e*a*X.factors u)) := by
  simp only [bond,cascade,factors_tail,integral_const,probReal_univ,one_smul]
  rfl

lemma siteAt_eq (X : PositiveTrial) (k : ℕ) (a : ℝ) (e : Fin n → Bool) :
    siteAt X.trial k n a e = roll (Measure.pi fun _ : Fin n => uniform k) X.levels
      (fun z => log (valueAt a fun i => sign (e i)*X.factors (fun j => z j i))) := by
  unfold siteAt cascade
  have h (u : Fin n → Block k) (z : ℕ → Fin n → Block k) (i : Fin n) :
      product X.trial (fun j => join u z j i) = X.factors (fun j => z j i) := rfl
  simp only [h,integral_const,probReal_univ,one_smul]
  rfl

lemma factor_log (ha : Tiny a) (hβ : tanh β = a) {x e : ℝ} (he : |e| ≤ 1) (hx : |x| ≤ 1) :
    log (cosh β + sinh β*(e*x)) = log (cosh β) + log (1+e*a*x) := by
  have hu := factor_bound (small_fan ha (m:=1/2) (by constructor <;> norm_num)) hx he
  rw [←log_mul (cosh_pos β).ne' (by linarith [hu.1])]
  congr 1
  rw [←hβ,tanh_eq_sinh_div_cosh]
  have := cosh_pos β
  field_simp

lemma average_eq (hβ : tanh β = a) (v : Fin n → ℝ) :
    spinAverage β v = (cosh β)^n * valueAt a v := by
  have h₁ (x : ℝ) : cosh β+sinh β*x = cosh β*(1+a*x) := by
    rw [←hβ,tanh_eq_sinh_div_cosh]
    have := cosh_pos β
    field_simp
  have h₂ (x : ℝ) : cosh β-sinh β*x = cosh β*(1-a*x) := by
    simpa [sub_eq_add_neg] using h₁ (-x)
  simp only [spinAverage,h₁,h₂,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,valueAt]
  ring

end PositiveTrial


end
end OddSpin.Literal
