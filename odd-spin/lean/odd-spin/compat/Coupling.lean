-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Erasure

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Counts

variable {α : Type} [DecidableEq α] [Fintype α]

theorem duplicate_bound {B : ℝ} {G : List α → ℝ} (h : Regular G B)
    (r : ℝ≥0) (P : FiniteLaw α) :
    |randomLength r P G - occupied r P (fun X => G X.toList)| ≤
      B*((r:ℝ) - occupied r P (fun X => X.card)) := by
  let c := fun k => sampling P k (fun xs => (xs.toFinset.card:ℝ))
  have hi : Integrable c (poissonMeasure r) :=
    finiteSets_int r P (fun X => X.card)
  have ht := ((poisson_integrable_count r).sub hi).const_mul B
  change |(∫ k, sampling P k G ∂poissonMeasure r) -
    ∫ k, sampling P k (fun xs => G xs.toFinset.toList) ∂poissonMeasure r| ≤
      B*((r:ℝ)-(∫ k, c k ∂poissonMeasure r))
  rw [← integral_sub (h.integrable r P) (finiteSets_int r P (fun X => G X.toList)),
    ← poisson_mean r,← integral_sub (poisson_integrable_count r) hi,← integral_const_mul,
    ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ht
  apply ae_of_all
  intro k
  have he := samp_abs P k (G := fun xs => G xs-G xs.toFinset.toList)
    (H := fun xs => B*((xs.length:ℝ)-xs.toFinset.card)) (duplicate_lips h)
  rw [samp_sub,samp_mul,samp_sub,samp_len] at he
  rw [Real.norm_eq_abs]
  exact he

lemma rate_bounds (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ 1 - Real.exp (-r) ∧ 1 - Real.exp (-r) ≤ r ∧
    r - (1 - Real.exp (-r)) ≤ r^2 := by
  refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)),
    by linarith [Real.add_one_le_exp (-r)],?_⟩
  have he := Real.add_one_le_exp r
  have ht : Real.exp (-r) * (r+1) ≤ 1 := by
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos r),mul_one]
    exact he
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-r)) hr]

theorem poisson_site [Nonempty α] {xs : List α} (hu : xs.toFinset = Finset.univ)
    (hn : xs.Nodup) {r : ℝ≥0} (hr : (r:ℝ) ≤ 1)
    {G : List α → ℝ} {B : ℝ} (h : Regular G B) :
    |retain (r:ℝ) xs G - randomLength (r * Fintype.card α) FiniteLaw.uniform G| ≤
    2*B*Fintype.card α*(r:ℝ)^2 := by
  let t := 1-Real.exp (-(r:ℝ))
  obtain ⟨h0,h1,h2⟩ := rate_bounds r r.coe_nonneg
  have hl := List.toFinset_card_of_nodup hn
  rw [hu,Finset.card_univ] at hl
  have hc := duplicate_bound h (r*Fintype.card α) FiniteLaw.uniform
  rw [occupied_law hu hn,retained_regular _ hn h,retained_length _ hn,
    NNReal.coe_mul,NNReal.coe_natCast,← hl, abs_sub_comm] at hc
  have hd := retention_rate r.coe_nonneg hr h0 (h1.trans hr) xs G h.order h.cost
  rw [abs_of_nonneg (sub_nonneg.mpr h1),← hl] at hd
  refine (abs_sub_le _ (retain t xs G) _).trans ((add_le_add hd hc).trans ?_)
  refine le_trans (b := 2*B*Fintype.card α*((r:ℝ)-(1-Real.exp (-(r:ℝ))))) ?_
    (mul_le_mul_of_nonneg_left h2 (by have := h.pos; positivity))
  exact le_of_eq (by ring)

end Counts

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
