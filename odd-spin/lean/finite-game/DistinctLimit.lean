import Distinct

namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Ground

open Counts

variable {κ : Type} [Fintype κ] [Nonempty κ] {p n : ℕ}

lemma de_poisson (hn : 0 < n) {G : List (Counts.Bond κ n p) → ℝ}
    (h : Regular G 1) (z : ℝ) (d : ℝ≥0) (u : Bool) :
    error u d n (distinctLaw n p) G z ≤
      error true d n (distinctLaw n p) G z + (√((d:ℝ)*n)+1)/n := by
  cases u
  · simp only [error,Bool.false_eq_true,ite_true,ite_false,← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hh := (abs_le.mp (floor_err (d*n) (distinctLaw n p) (dist_lips h.cost (n*z)))).2
    rw [NNReal.coe_mul,NNReal.coe_natCast] at hh
    linarith
  · exact le_add_of_nonneg_right (by positivity)

lemma use_distinct (d : ℝ≥0) (u : Bool) (z : ℝ) (G : ∀ n, List (Counts.Bond κ n p) → ℝ)
    (h : ∀ n, Regular (G n) 1)
    (hv : Tendsto (fun n => error true d n (bondLaw n p) (G n) z) atTop (𝓝 0)) :
    Tendsto (fun n => error u d n (distinctLaw n p) (G n) z) atTop (𝓝 0) := by
  have ht := (hv.add ((tendsto_const_nhds (x:=(d:ℝ)*2*((p:ℝ)+1)^2)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)))).add ((poisson_vanish d).add
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))))
  simp only [add_zero,← add_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun n => error_ge _ _ _ _ _ _)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (de_poisson hn (h n) z d u).trans (add_le_add (distinct_error hn (h n) z d) le_rfl)

theorem signed_distinct (p : ℕ) {d : ℝ≥0} (hd : 0 < d) (fixed : Bool) :
    Tendsto (fun n => error fixed d n (distinctLaw n p) (fun xs => (maxXOR xs:ℝ))
      (satValue p d)) atTop (𝓝 0) :=
  use_distinct d fixed _ (fun _ xs => (maxXOR xs:ℝ))
    (fun n => xor_regular n p) (signed_XOR p hd true)

theorem max_three_distinct {d : ℝ≥0} (hd : 0 < d) :
    Tendsto (fun n => sampling (distinctLaw (κ := Spin) n 2) ⌊(d:ℝ)*n⌋₊
      (fun xs => |(maxXOR xs:ℝ)-n*satValue 2 d|) / n) atTop (𝓝 0) :=
  signed_distinct 2 hd true

#print axioms signed_distinct
#print axioms max_three_distinct

end Ground

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible

