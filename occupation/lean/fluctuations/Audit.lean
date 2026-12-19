import Fluctuations
import Lean.Util.CollectAxioms

open Lean

def checkRoots : Array Name := #[
  ``Occupy.Product.takeFirst_meas,
  ``Occupy.Product.countLaw_prob,
  ``Occupy.Product.countLaw_single,
  ``Occupy.Product.exists_process,
  ``Occupy.Product.coord_prob,
  ``Occupy.Product.finite_sum,
  ``Occupy.Product.finite_mean,
  ``Occupy.Product.part_zero,
  ``Occupy.Product.part_pos,
  ``Occupy.Product.norm2_eq,
  ``Occupy.Product.norm2_step,
  ``Occupy.Product.norm2_mono,
  ``Occupy.Product.norm2_limit,
  ``Occupy.Product.mean_part,
  ``Occupy.Product.square_part,
  ``Occupy.Product.extend_eq,
  ``Occupy.Product.extend_nn,
  ``Occupy.Product.mixed,
  ``Occupy.Product.adjacent,
  ``Occupy.Product.difference,
  ``Occupy.Product.speed_mem,
  ``Occupy.Product.unit_bound,
  ``Occupy.Product.square_tendsto,
  ``Occupy.Product.ceiling,
  ``Occupy.Product.gain_le,
  ``Occupy.Product.norm_formula,
  ``Occupy.Product.sub_formula,
  ``Occupy.Product.sum_limit,
  ``Occupy.Product.bound_series,
  ``Occupy.Product.inner_one,
  ``Occupy.Product.limit_product,
  ``Occupy.Product.odds_le,
  ``Occupy.Product.inverse_part,
  ``Occupy.Product.indicator_le,
  ``Occupy.Product.positive,
  ``Occupy.Product.finite_test,
  ``Occupy.Product.limit_test,
  ``Occupy.Statement.infinite_product,
  ``Occupy.Statement.incidence_product,
  ``Occupy.Statement.dual_product
]

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for root in checkRoots do
    let deps ← collectAxioms root
    for dep in deps do
      unless allowed.contains dep do
        throwError "Unexpected axiom {dep} in {root}"
    logInfo m!"{root} uses {deps}"

#check Occupy.Statement.infinite_product
#check Occupy.Statement.incidence_product
#check Occupy.Statement.dual_product
