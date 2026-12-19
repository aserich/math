-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import SetMean

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Counts

lemma pgf (r : ℝ≥0) (t : ℝ) :
    (∫ k : ℕ, t^k ∂poissonMeasure r) = Real.exp (-(r:ℝ) + (r:ℝ)*t) := by
  rw [integral_poissonMeasure,Real.exp_add]
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*t)).mul_left (Real.exp (-(r:ℝ)))
  rw [← Real.exp_eq_exp_ℝ] at h
  refine Eq.trans ?_ h.tsum_eq
  exact tsum_congr fun k => by rw [smul_eq_mul,mul_pow]; ring

variable {α : Type} [DecidableEq α]

def allowed (A : Finset α) (a : α) : ℝ := if a ∈ A then 1 else 0

lemma down_step (A : Finset α) (a : α) (xs : List α) :
    contained A (a::xs).toFinset = allowed A a * contained A xs.toFinset := by
  by_cases ha : a ∈ A <;>
    simp [contained,allowed,ha,Finset.insert_subset_iff]

lemma retain_down (t : ℝ) (xs : List α) (A : Finset α) :
    retain t xs (fun ys => contained A ys.toFinset) =
    (xs.map (fun a => t*allowed A a+(1-t))).prod := by
  induction xs with
  | nil => simp [retain,contained]
  | cons a xs ih =>
    rw [retain,List.map_cons,List.prod_cons,← ih,← retention_mul]
    congr 1
    funext ys
    rw [down_step]; ring

variable [Fintype α]

lemma allowed_sum (A : Finset α) : (∑ a, allowed A a) = (A.card:ℝ) := by
  simp [allowed]

lemma sample_down (P : FiniteLaw α) (A : Finset α) (k : ℕ) :
    sampling P k (fun xs => contained A xs.toFinset) = (P.expect (allowed A))^k := by
  induction k with
  | zero => simp [sampling,contained]
  | succ k ih =>
    rw [sampling]
    simp_rw [down_step,samp_mul,ih]
    rw [FiniteLaw.expect_mul_right,pow_succ']

lemma occupied_law [Nonempty α] {xs : List α} (hu : xs.toFinset = Finset.univ)
    (hn : xs.Nodup) (r : ℝ≥0) :
    occupied (r * Fintype.card α) (FiniteLaw.uniform : FiniteLaw α) =
    retainedSet (1-Real.exp (-(r:ℝ))) xs := by
  apply down_determines
  intro A
  change (∫ k : ℕ, sampling FiniteLaw.uniform k (fun ys => contained A ys.toFinset)
    ∂poissonMeasure (r*Fintype.card α)) =
    retain _ xs (fun ys => contained A ys.toFinset)
  simp_rw [sample_down]
  rw [pgf,FiniteLaw.expect_uniform,allowed_sum,retain_down,← List.prod_toFinset _ hn,hu]
  let g := fun a => -(r:ℝ) + (r:ℝ)*allowed A a
  have he : (fun a => (1-Real.exp (-(r:ℝ)))*allowed A a+(1-(1-Real.exp (-(r:ℝ))))) =
      fun a => Real.exp (g a) := by
    funext a
    by_cases h : a ∈ A <;> simp [g,allowed,h]
  rw [he,← Real.exp_sum]
  unfold g
  rw [Finset.sum_add_distrib,← Finset.mul_sum,allowed_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,NNReal.coe_mul,NNReal.coe_natCast]
  congr 1
  have hp : (Fintype.card α:ℝ) ≠ 0 := by positivity
  field_simp

end Counts

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
