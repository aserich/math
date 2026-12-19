-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Laboratory

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Cavity

open Fusion Counts
attribute [local instance] carrierMeasurable carrierBorel

variable {L N : ℕ}

def bins (n : ℕ) (μ : Measure (Fin (n+1))) [IsProbabilityMeasure μ] : FiniteLaw (Fin (n+1)) where
  weight i := μ.real {i}
  nonneg _ := measureReal_nonneg
  total := by
    simp

lemma bins_mean (n : ℕ) (μ : Measure (Fin (n+1))) [IsProbabilityMeasure μ] (f : Fin (n+1) → ℝ) :
    (bins n μ).expect f = ∫ z, f z ∂μ :=
  (integral_fintype Integrable.of_finite).symm

variable (X : Experiment L N)

def Experiment.bin (n : ℕ) (z : X.Z) : Fin (n+1) :=
  ⟨min n (X.record z),Nat.lt_succ_of_le (min_le_left _ _)⟩

lemma Experiment.bin_meas (n : ℕ) : Measurable (X.bin n) :=
  (measurable_of_countable (fun i => (⟨min n i,Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (n+1)))).comp X.meas

instance Experiment.bin_prob (n : ℕ) : IsProbabilityMeasure (X.μ.map (X.bin n)) :=
  (Measure.isProbabilityMeasure_map_iff (X.bin_meas n).aemeasurable).mpr X.prob

def Experiment.finite (n : ℕ) : Population L N where
  α := Fin (n+1)
  P := bins n (X.μ.map (X.bin n))
  net i := X.decode i

lemma finite_average (n : ℕ) (g : Net L N → ℝ) :
    (X.finite n).P.expect (fun a => g ((X.finite n).net a)) =
      ∫ z, g (X.decode (X.bin n z)) ∂X.μ :=
  (bins_mean n _ (fun i => g (X.decode i))).trans
    (integral_map (X.bin_meas n).aemeasurable (measurable_of_countable _).aestronglyMeasurable)

def loss (n : ℕ) (z : X.Z) : ℝ := if n < X.record z then 2 else 0
def tailMass (n : ℕ) := ∫ z, loss X n z ∂X.μ

lemma loss_meas (n : ℕ) : Measurable (loss X n) :=
  (measurable_of_countable (fun i : ℕ => if n < i then (2:ℝ) else 0)).comp X.meas

lemma loss_bound (n : ℕ) (z : X.Z) : ‖loss X n z‖ ≤ 2 := by
  unfold loss
  split <;> norm_num

lemma tail_fades : Tendsto (tailMass X) atTop (𝓝 0) := by
  have hh := tendsto_integral_filter_of_dominated_convergence (μ := X.μ)
    (F := loss X) (f := fun _ => 0) (l := atTop) (fun _ => 2)
    (Eventually.of_forall fun n => (loss_meas X n).aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ (loss_bound X n))
    (integrable_const _) (ae_of_all _ fun z => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (X.record z)] with n hn
      simp only [loss,not_lt.mpr hn,ite_false])
  rw [integral_zero] at hh
  exact hh

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
