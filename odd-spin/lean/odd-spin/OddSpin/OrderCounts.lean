module
public import OddSpin.PoissonPath

@[expose] public section
open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
namespace OddSpin.Join
noncomputable section
variable {F G : Counts → ℝ} {B : ℝ} {r s : Rates} {d e : ℝ≥0} {p : Counts}


/-! # Splitting Poisson lists -/
open Finset
def pn (d : ℝ≥0) (n : ℕ) := (poissonMeasure d).real {n}
def pn₂ (r : Rates) (n : Counts) := pn r.1 n.1 * pn r.2 n.2

lemma point_prob (r : Rates) (n : Counts) : (law r).real {n} = pn₂ r n := by
  rcases n with ⟨i,j⟩
  rw [measureReal_def,law,← Set.singleton_prod_singleton,Measure.prod_prod,ENNReal.toReal_mul]
  rfl

lemma pn_succ (d : ℝ≥0) (n : ℕ) : (n+1:ℝ)*pn d (n+1) = d*pn d n := by
  simp only [pn,poissonMeasure_real_singleton,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp

def bySize (r : Rates) (F : Counts → ℝ) (k : ℕ) :=
  ∑ n ∈ antidiagonal k, pn₂ r n * F n

def countsEq : ((k : ℕ) × ↥(antidiagonal k)) ≃ Counts where
  toFun w := w.2.val
  invFun n := ⟨n.1+n.2,n,mem_antidiagonal.mpr rfl⟩
  left_inv := by
    rintro ⟨k,x,hk⟩
    obtain rfl := mem_antidiagonal.mp hk
    rfl
  right_inv := by intro; rfl

lemma size_sum (h : Integrable F (law r)) : HasSum (bySize r F) (pressure F r) := by
  have h₁ : HasSum (fun n => pn₂ r n * F n) (pressure F r) := by
    rw [← Measure.sum_smul_dirac (law r)] at h
    have h₀ := hasSum_integral_measure h
    simp only [integral_smul_measure,integral_dirac,Measure.sum_smul_dirac,
      ←measureReal_def,point_prob,smul_eq_mul] at h₀
    exact h₀
  apply (countsEq.hasSum_iff.mpr h₁).sigma
  intro n
  rw [bySize,←sum_attach,attach_eq_univ]
  exact hasSum_fintype _

lemma size_step (r : Rates) (F : Counts → ℝ) (k : ℕ) :
    (k+1:ℝ)*bySize r F (k+1) = r.1 * bySize r (fun n => F (n+left)) k +
      r.2 * bySize r (fun n => F (n+right)) k := by
  have hl : ∑ n ∈ antidiagonal (k+1), (n.1:ℝ)*(pn₂ r n * F n) =
      r.1 * bySize r (fun n => F (n+left)) k := by
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.cast_zero,zero_mul,zero_add,bySize,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp only [pn₂,left,Nat.cast_succ]
    rw [←mul_assoc,←mul_assoc,pn_succ]
    simp only [mul_assoc]
    rfl
  have hr : ∑ n ∈ antidiagonal (k+1), (n.2:ℝ)*(pn₂ r n * F n) =
      r.2 * bySize r (fun n => F (n+right)) k := by
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero,zero_mul,zero_add,bySize,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp only [pn₂,right,Nat.cast_succ]
    rw [←mul_assoc,mul_left_comm,pn_succ]
    change _ = _ * (_*F (n.1,n.2+1))
    ring
  rw [←hl,←hr,←Finset.sum_add_distrib,bySize,Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← add_mul]
  have he : (n.1:ℝ)+n.2 = k+1 := by exact_mod_cast mem_antidiagonal.mp hn
  rw [he]


end
end OddSpin.Join
