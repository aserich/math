-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import JointTests

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Cavity

open Fusion Counts
attribute [local instance] carrierMeasurable carrierBorel

variable {p k L N : ℕ} {B ε : ℝ} {F : Table κ p}
  {X : Experiment L N} {R : Population L N} {d : ℝ≥0}

def plain (F : Table κ p) (L : ℕ) (j : Fin (p+1)) : Tests κ (fun k => Inputs k p) L :=
  fun _ => Raw F L j

def fresh (F : Table κ p) (j : Fin (p+1)) (v : control L p) : Tests κ (fun k => Inputs k p) L :=
  fun _ => changed F j v

def veteran (F : Table κ p) (j : Fin (p+1)) (v : control L p) :
    Tests κ (fun k => Inputs k p ⊕ Unit) L := fun _ => oldTest F j v

def batch (F : Table κ p) (L : ℕ) : Tests κ (fun k => Inputs k (p+1)) L :=
  fun _ e _ => extra F L e

def excessRate (p : ℕ) (d : ℝ≥0) : ℝ≥0 := p*d

lemma ideal_plain (F : Table κ p) (j : Fin (p+1)) (R : Population L N) (k : ℕ) :
    ideal R (plain F L j) k = proxy F j R.law R.src k := by
  simp only [ideal,plain,Raw,← coin_mean,predict_star,FiniteLaw.expect_const]
  rfl

lemma ideal_fresh (F : Table κ p) (j : Fin (p+1)) (R : Population L N) (v : control L p) (k : ℕ) :
    ideal R (fresh F j v) k = withNew F j R.law R.src v k := by
  simp only [ideal,fresh,changed,predict_star]
  rfl

lemma ideal_old (F : Table κ p) (j : Fin (p+1)) (R : Population L N) (v : control L p) (k : ℕ) :
    ideal R (veteran F j v) k = proxy F j R.law R.src k + field F (mixing R.law R.src) v :=
  predict_old R F j v k

lemma ideal_batch (F : Table κ p) (R : Population L N) (k : ℕ) :
    ideal R (batch F L) k = (k:ℝ)*edge F (mixing R.law R.src) := by
  simp only [ideal,batch,← coin_mean,FiniteLaw.expect_const,predict_bonds]

lemma model_fresh (F : Table κ p) (j : Fin (p+1)) (R : Population L N)
    (v : control L p) (d : ℝ≥0) :
    (∫ k, ideal R (fresh F j v) k ∂poissonMeasure (intensity p d)) =
      siteVal d F (reference R.law j R.src) + first d F (reference R.law j R.src) v := by
  obtain ⟨B,hb,hf⟩ := finite_bound F
  have hi := poisson_integrable_linear (intensity p d) (model_bound
    (Q := plain F L j) (fun _ => raw_fits hb hf j) R)
  have hg := poisson_integrable_linear (intensity p d) (model_bound
    (Q := fresh F j v) (fun _ => changed_fits hf j v) R)
  rw [funext (ideal_plain F j R)] at hi
  rw [funext (ideal_fresh F j R v)] at hg
  simp_rw [ideal_fresh]
  rw [← proxy_site,← new_marginal,integral_sub hg hi,add_sub_cancel]

lemma model_old (F : Table κ p) (j : Fin (p+1)) (R : Population L N)
    (v : control L p) (d : ℝ≥0) :
    (∫ k, ideal R (veteran F j v) k ∂poissonMeasure (intensity p d)) =
      siteVal d F (reference R.law j R.src) + field F (mixing R.law R.src) v := by
  obtain ⟨B,hb,hf⟩ := finite_bound F
  have hi := poisson_integrable_linear (intensity p d) (model_bound
    (Q := plain F L j) (fun _ => raw_fits hb hf j) R)
  rw [funext (ideal_plain F j R)] at hi
  simp_rw [ideal_old]
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul,proxy_site]

lemma model_batch (F : Table κ p) (R : Population L N) (d : ℝ≥0) :
    (∫ k, ideal R (batch F L) k ∂poissonMeasure (excessRate p d)) =
      (p:ℝ)*d*edge F (mixing R.law R.src) := by
  simp_rw [ideal_batch]
  rw [integral_mul_const,poisson_mean,excessRate,NNReal.coe_mul,NNReal.coe_natCast]

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
