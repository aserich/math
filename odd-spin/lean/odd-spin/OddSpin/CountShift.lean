module
public import OddSpin.CountingMesh

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! Restore the scalar constants in the spin trace and edge correction. -/

open Real ProbabilityTheory
variable {n k p : ℕ} {a b d β : ℝ}

namespace PositiveTrial

lemma site_eq (X : PositiveTrial) (k n : ℕ) (ha : Tiny a) (hβ : tanh β = a) :
    X.site k β n = n*log (cosh β)+degreeValue X.trial k a n := by
  change _ = _ + signs (fun e : Fin n → Bool => siteAt X.trial k n a e)
  rw [site,← signs_shift]
  refine congrArg signs (funext fun e => ?_)
  rw [siteAt_eq]
  let f (z : ℕ → Fin n → Block k) :=
    log (valueAt a fun i => sign (e i)*X.factors (fun j => z j i))
  have hb (z : ℕ → Fin n → Block k) :
      valueAt a (fun i => sign (e i)*X.factors (fun j => z j i)) ∈ Icc (lower n) (upper n) := by
    refine site_bound (small_fan ha (m:=1/2) (by constructor <;> norm_num)) ?_
    intro i
    simpa only [abs_mul,abs_sign,one_mul] using X.abs_factors (fun j => z j i)
  have hf : Measurable f := by unfold f valueAt; fun_prop
  rw [←roll_shift _ X.positive hf (fun z => log_mem (lower_pos n) (hb z)) _]
  refine congrArg (roll _ _) (funext fun z => ?_)
  rw [average_eq hβ,Real.log_mul (by positivity) ((lower_pos n).trans_le (hb z).1).ne',Real.log_pow]

lemma edges_eq (X : PositiveTrial) (p n : ℕ) (ha : Tiny a) (hβ : tanh β = a) :
    X.edges p β n = n*(log (cosh β)+(bond X.trial p a 1 + bond X.trial p a (-1))/2) := by
  let c := log (cosh β)
  let f (b : Bool) (z : ℕ → Block p) := log (1+sign b*a*X.factors z)
  have hf (b) : Measurable (f b) := by unfold f; fun_prop
  have hh := small_fan ha (m:=1/2) (by constructor <;> norm_num)
  have hb (b) (z) : f b z ∈ Icc (log (1/2:ℝ)) (log 2) :=
    log_mem (by norm_num) (factor_bound hh (X.abs_factors z) (abs_sign b).le)
  let g (b : Bool) := c + bond X.trial p a (sign b)
  have hg (b : Bool) (z : ℕ → Block p) :
      log (cosh β + sinh β*(sign b*X.factors z)) = c + f b z :=
    factor_log ha hβ (abs_sign b).le (X.abs_factors z)
  trans signs (fun e : Fin n → Bool => ∑ i, g (e i))
  · unfold edges
    refine congrArg signs (funext fun e => ?_)
    simp only [hg]
    rw [independent_roll (uniform p) X.positive (fun i z => c + f (e i) z)
      (fun i => measurable_const.add (hf _))
      (l:=c+log (1/2:ℝ)) (r:=c+log 2)
      (fun i z => ⟨add_le_add_right (hb _ z).1 _,add_le_add_right (hb _ z).2 _⟩)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [roll_shift _ X.positive (hf _) (hb _) _]
    exact congrArg (c + ·) (X.bond_eq p a (sign (e i))).symm
  · rw [signs_sum]
    simp only [g,sign,c]
    ring

/-- Deterministic two-Poisson functional in the counting convention.
The additive constant is independent of every mesh and mark. -/
theorem functional_eq (X : PositiveTrial) (hp : 1 ≤ p) (b : ℝ)
    (ha : Tiny a) (hβ : tanh β = a) :
    X.functional p (b^2/a^2) β = Physical.shift (b^2/a^2) β + Literal.J X.trial p b a := by
  have hh := small_fan ha (m:=1/2) (by constructor <;> norm_num)
  have hi : Integrable (degreeValue X.trial (p-1) a) (poissonMeasure (rate p b a)) := by
    refine OAI.DilutedSpinGlass.poisson_integrable_linear _ (A:=0) (B:=log 2) fun n => ?_
    simpa [mul_comm] using bounded_degree hh X.trial n (p-1)
  unfold rate at hi
  unfold functional Physical.shift Literal.J rate
  simp only [X.site_eq _ _ ha hβ, X.edges_eq _ _ ha hβ]
  rw [integral_add ((OneStep.poisson_first _).mul_const _) hi,integral_mul_const,
    integral_mul_const,OAI.DilutedSpinGlass.poisson_mean,OAI.DilutedSpinGlass.poisson_mean,
    Real.coe_toNNReal _ (by positivity),Real.coe_toNNReal _ (by positivity),
    Nat.cast_sub hp, Nat.cast_one]
  ring

end PositiveTrial

end
end OddSpin.Literal
