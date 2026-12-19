import MeanLimit

namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Ground

open Counts

/-- Both Poisson and fixed counts, with replacement. -/
theorem signed_ground_state (p : ℕ) {d : ℝ≥0} (hd : 0 < d) (fixed : Bool) :
    Tendsto (fun n => error fixed d n (bondLaw n p) best (solution p d)) atTop (𝓝 0) :=
  errors (α:=fun n => Counts.Bond Spin n p) (fun n => bondLaw n p) (fun _ => best)
    (fun n => best_regular n p) fixed (energy_game p hd)

/-- For arity p+1, the L1 limit of Max-XOR per variable. -/
theorem signed_XOR (p : ℕ) {d : ℝ≥0} (hd : 0 < d) (fixed : Bool) :
    Tendsto (fun n => error fixed d n (bondLaw n p) (fun xs => (maxXOR xs:ℝ))
      (satValue p d)) atTop (𝓝 0) :=
  errors (α:=fun n => Counts.Bond Spin n p) (fun n => bondLaw n p) (fun _ xs => (maxXOR xs:ℝ))
    (fun n => xor_regular n p) fixed (optimum_game p hd)

/-- Max-3-XOR with floor(d n) equations. -/
theorem max_three_XOR {d : ℝ≥0} (hd : 0 < d) :
    Tendsto (fun n => sampling (bondLaw n 2) ⌊(d:ℝ)*n⌋₊
      (fun xs => |(maxXOR xs:ℝ)-n*satValue 2 d|) / n) atTop (𝓝 0) :=
  signed_XOR 2 hd true

#print axioms signed_ground_state
#print axioms signed_XOR
#print axioms max_three_XOR

end Ground

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
