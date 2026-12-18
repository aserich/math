module
public import Selection.Transport

/-! A concrete transport plan for empirical posterior laws before and after insertion. -/
@[expose] public section
open Real MeasureTheory Selection Finset Filter Topology
open scoped ENNReal
noncomputable section
namespace Sparse.Transport
variable {Q : Type} [Fintype Q] {n : ℕ}
abbrev Law (Q : Type) [Fintype Q] := Selection.Dist Q
abbrev Coupling (Q : Type) [Fintype Q] := Measure (Law Q × Law Q)

def couples (μ ν : Trial Q) (γ : Coupling Q) : Prop :=
  IsProbabilityMeasure γ ∧ ∀ g : Law Q → ℝ, Continuous g →
    (∫ x, g x.1 ∂γ) = av μ g ∧ (∫ x, g x.2 ∂γ) = av ν g

/-- Kantorovich formulation with both marginals specified by continuous tests. -/
def wasserstein (μ ν : Trial Q) :=
  sInf {c | ∃ γ, couples μ ν γ ∧ (∫ x, delta x.1 x.2 ∂γ) = c}

theorem w_le {μ ν : Trial Q} {γ : Coupling Q} (h : couples μ ν γ) :
    wasserstein μ ν ≤ ∫ x, delta x.1 x.2 ∂γ :=
  csInf_le ⟨0,fun _ ⟨_,_,he⟩ => he ▸ integral_nonneg fun _ => delta_nn _ _⟩ ⟨γ,h,rfl⟩

theorem w_nonneg (μ ν : Trial Q) : 0 ≤ wasserstein μ ν :=
  Real.sInf_nonneg fun _ ⟨_,_,he⟩ => he ▸ integral_nonneg fun _ => delta_nn _ _

theorem diameter (x y : Law Q) : delta x y ≤ 2 := by
  refine (sum_le_sum (s:=univ) (f:=fun i => |x i - y i|) (g:=fun i => x i + y i)
    fun i _ => (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (x.nn i),abs_of_nonneg (y.nn i)])).trans_eq ?_
  rw [sum_add_distrib,x.one,y.one,one_add_one_eq_two]

variable [NeZero n]

def atoms (x : Fin n → Law Q × Law Q) : Coupling Q :=
  ∑ i, ENNReal.ofReal (uni n i) • Measure.dirac (x i)

theorem atoms_int (x : Fin n → Law Q × Law Q) (g : Law Q × Law Q → ℝ) :
    Integrable g (atoms x) ∧ (∫ z, g z ∂atoms x) = (uni n).E (fun i => g (x i)) := by
  have h (i : Fin n) (_ : i ∈ univ) : Integrable g
      (ENNReal.ofReal (uni n i) • Measure.dirac (x i)) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨integrable_finsetSum_measure.mpr h, ?_⟩
  rw [atoms,integral_finsetSum_measure h]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_ofReal ((uni n).nn i)]

def plan (q : Selection.Dist (Config Q n)) (x : Selection.Dist (Config Q (n+1))) : Coupling Q :=
  ENNReal.ofReal (1 / ((n:ℝ)+1)) • atoms (fun i => (marg x 0, marg q i)) +
  ENNReal.ofReal (ratio n) • atoms (fun i => (marg x i.succ, marg q i))

theorem plan_int (q : Selection.Dist (Config Q n)) (x : Selection.Dist (Config Q (n+1)))
    (f : Law Q × Law Q → ℝ) :
    (∫ z, f z ∂plan q x) =
      (uni n).E (fun i => f (marg x 0, marg q i)) / ((n:ℝ)+1) +
      ratio n * (uni n).E (fun i => f (marg x i.succ, marg q i)) := by
  rw [plan,integral_add_measure ((atoms_int _ f).1.smul_measure ENNReal.ofReal_ne_top)
    ((atoms_int _ f).1.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
    integral_smul_measure, (atoms_int _ f).2,(atoms_int _ f).2,ENNReal.toReal_ofReal
    (by positivity),ENNReal.toReal_ofReal (ratio_nonneg _),smul_eq_mul,smul_eq_mul]
  ring

theorem plan_couples (q : Selection.Dist (Config Q n)) (x : Selection.Dist (Config Q (n+1))) :
    couples (empirical x) (empirical q) (plan q x) := by
  constructor
  · have h := plan_int q x (fun _ => 1)
    simp only [integral_const,smul_eq_mul,mul_one,Selection.Dist.const,ratio_eq] at h
    have hu : (plan q x).real Set.univ = 1 := by linarith
    have hne : plan q x Set.univ ≠ ⊤ := by
      intro he
      simp [Measure.real_def,he] at hu
    exact ⟨by rw [← ENNReal.ofReal_toReal hne, ← Measure.real_def, hu, ENNReal.ofReal_one]⟩
  intro g hg
  constructor
  · rw [plan_int,emp_old x hg]; simp only [Selection.Dist.const]
  rw [plan_int,empirical_test q hg,ratio_eq]
  unfold uni
  ring

theorem old_new (q : Selection.Dist (Config Q n)) (x : Selection.Dist (Config Q (n+1))) :
    wasserstein (empirical x) (empirical q) ≤ 2 / ((n:ℝ)+1) +
      (uni n).E (fun i => delta (marg x i.succ) (marg q i)) := by
  apply (w_le (plan_couples q x)).trans
  rw [plan_int]
  apply add_le_add
  · exact div_le_div_of_nonneg_right (((uni n).mono fun i => diameter _ _).trans_eq
      ((uni n).const _)) (by positivity)
  exact mul_le_of_le_one_left ((uni n).nonneg fun _ => delta_nn _ _) (ratio_le n)
end Sparse.Transport
