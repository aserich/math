module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal RealInnerProductSpace

namespace OddSpin.Join

noncomputable section

/-!
Two independent Poisson counts. The only mark-dependent input later
is the expected log value at fixed counts and its joining identity.
-/

abbrev Rates := ℝ≥0 × ℝ≥0
abbrev Counts := ℕ × ℕ

def law (r : Rates) : Measure Counts :=
  (poissonMeasure r.1).prod (poissonMeasure r.2)

instance (r : Rates) : IsProbabilityMeasure (law r) := by
  unfold law
  infer_instance

theorem law_axes (r : Rates) : law r =
    ((poissonMeasure r.1).map (AddMonoidHom.inl ℕ ℕ)) ∗
    ((poissonMeasure r.2).map (AddMonoidHom.inr ℕ ℕ)) := by
  rw [Measure.conv, Measure.map_prod_map _ _ .of_discrete .of_discrete,
      Measure.map_map .of_discrete .of_discrete]
  have hid : (fun x : Counts × Counts => x.1 + x.2) ∘
      Prod.map (AddMonoidHom.inl ℕ ℕ) (AddMonoidHom.inr ℕ ℕ) = id := by
    funext x
    ext <;> simp
  rw [hid, Measure.map_id]
  rfl

theorem law_add (r s : Rates) : law (r+s) = law r ∗ law s := by
  rw [law_axes, law_axes r, law_axes s, Prod.fst_add, Prod.snd_add,
    ← poissonMeasure_conv_poissonMeasure, ← poissonMeasure_conv_poissonMeasure,
    Measure.map_conv_addMonoidHom _ .of_discrete,
    Measure.map_conv_addMonoidHom _ .of_discrete]
  rw [Measure.conv_assoc, Measure.conv_assoc, ← Measure.conv_assoc
      ((poissonMeasure s.1).map _), Measure.conv_comm ((poissonMeasure s.1).map _)
      ((poissonMeasure r.2).map _), Measure.conv_assoc]

theorem poisson_first (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n:ℝ)) (poissonMeasure r) ∧
    (∫ n : ℕ, (n:ℝ) ∂poissonMeasure r) = r := by
  let f := fun n : ℕ => Real.exp (-(r:ℝ)) * (r:ℝ)^n / (n.factorial:ℝ) * n
  have h : HasSum f (r:ℝ) := by
    have hh := (hasSum_one_poissonMeasure r).mul_left (r:ℝ)
    have h1 : HasSum (fun n => f (n+1)) (r:ℝ) := by
      rw [mul_one] at hh
      refine hh.congr_fun ?_
      intro n
      simp only [f, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field_simp
    simpa [f] using (hasSum_nat_add_iff (f := f) 1).mp h1
  have hi : Integrable (fun n : ℕ => (n:ℝ)) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    simpa [Real.norm_eq_abs, f] using h.summable
  exact ⟨hi, (hasSum_integral_poissonMeasure hi).unique h⟩

def size (n : Counts) : ℝ := n.1 + (n.2:ℝ)

theorem size_add (n m : Counts) : size (n+m) = size n + size m := by
  simp only [size, Prod.fst_add, Prod.snd_add, Nat.cast_add]
  ring

theorem size_integrable (r : Rates) : Integrable size (law r) :=
  (((poisson_first r.1).1.comp_fst (poissonMeasure r.2))).add
    ((poisson_first r.2).1.comp_snd (poissonMeasure r.1))

theorem size_mean (r : Rates) :
    (∫ n, size n ∂law r) = (r.1:ℝ) + (r.2:ℝ) := by
  unfold size law
  rw [integral_add ((poisson_first r.1).1.comp_fst (poissonMeasure r.2))
      ((poisson_first r.2).1.comp_snd (poissonMeasure r.1)),
    integral_fun_fst (fun n : ℕ => (n:ℝ)), integral_fun_snd (fun n : ℕ => (n:ℝ)),
    (poisson_first _).2, (poisson_first _).2]
  simp

/-- Poisson thinning with parameter t, written in nonnegative rates. -/
def rates (d : ℝ≥0) (t : ℝ) : Rates :=
   (d * (1-t).toNNReal,d * t.toNNReal)

theorem rates_masses (d : ℝ≥0) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((rates d t).1:ℝ) + ((rates d t).2:ℝ) = d := by
  simp only [rates, NNReal.coe_mul, Real.coe_toNNReal _ ht.1,
     Real.coe_toNNReal _ (sub_nonneg.mpr ht.2)]
  ring

theorem rates_mid (d : ℝ≥0) {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    rates d ((s+t)/2) = rates (d/2) s + rates (d/2) t := by
  have h : (s+t)/2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith [hs.1,ht.1], by linarith [hs.2,ht.2]⟩
  ext <;>
    simp only [rates, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, Prod.fst_add,
        Prod.snd_add, NNReal.coe_ofNat, Real.coe_toNNReal _ ht.1,
        Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ h.1,
        Real.coe_toNNReal _ (sub_nonneg.mpr ht.2),
        Real.coe_toNNReal _ (sub_nonneg.mpr hs.2),
        Real.coe_toNNReal _ (sub_nonneg.mpr h.2)] <;> ring

theorem rates_double (d : ℝ≥0) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    rates d t = rates (d/2) t + rates (d/2) t := by
  simpa only [add_self_div_two] using rates_mid d ht ht

end
end OddSpin.Join
