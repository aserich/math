import Predicates
import OddLower
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command

def auditRoots : Array Name := #[
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.prescribed_trees,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.exists_maximum,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.all_trees,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.insertion_at_penalized_maxima,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.reservoir_insertion,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.close_pressures,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.robust_error,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.penalty_bound,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.contact_coordinate,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.selectedCount_mean,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.pressure_slope,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.fluctuation,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.pressure_continuous,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.insertionLog_of_errors,
  ``OddLower.signed_lower,
  ``OddLower.cubic_lower,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.best_direction,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.uniform_move,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.select,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.replace_one,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.replace_all,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.finite_upper,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.terminal_endpoint,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Counts.poisson_site,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.finite_game,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.finite_poisson_game,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.poisson_upper,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.signed_identity,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.signed_upper,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.cubic_upper,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Fusion.fairGram,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Fusion.site_tangent,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Fusion.signed_reversible,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Fusion.stationary_upper,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Cavity.reference_edge,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Cavity.expand_cost,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Cavity.new_marginal,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Cavity.finite_comparison,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Cavity.predict_star,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Cavity.predict_old,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Cavity.predict_bonds,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Cavity.fit_from_scatter,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Cavity.physical_approximation,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Cavity.test_criterion,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Cavity.cavity_criterion,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Bulk.combined_fresh,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Bulk.combined_old,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Bulk.new_approx,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Bulk.old_approx,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Bulk.gain_row,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Bulk.step_bound,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Bulk.exchange_bound,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Bulk.scatter_eq,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Bulk.result_weighted,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Bulk.increment,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Bulk.exchange,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Bulk.graph_limit,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Bulk.value_limit,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.poisson_formula,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.signed_formula,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.counting_formula,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.cubic_formula,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Stationary.near_mp,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Stationary.stationary_formula,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Stationary.signed_stationary,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Ground.solution_eq,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Ground.thermal_bound,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Ground.solution_bracket,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Ground.frozen_game,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Ground.energy_game,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Ground.optimum_game,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Ground.sample_variance,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Ground.signed_ground_state,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Ground.signed_XOR,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Ground.max_three_XOR,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Ground.collision_prob,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Ground.distinct_error,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Ground.signed_distinct,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.Ground.max_three_distinct,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.CSP.shuffled,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.CSP.switch_self,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.CSP.slot_flip,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.CSP.unary_reversal,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.CSP.pressure_shuffle,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.CSP.literal_formula,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.CSP.opt_regular,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.CSP.squeeze,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.CSP.thermal_bound,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.CSP.solution_bracket,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.CSP.frozen_game,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.CSP.energy_game,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.CSP.max_csp,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.CSP.optimum_count,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.CSP.distinct_csp,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.CSP.max_predicate,
  ``OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement.CSP.max_three_sat
]

/- Check the axiom dependencies of each declaration. Then build one
   ordinary conjunction whose proof terms are precisely these theorems,
   so the Lean4Lean fresh-environment entry point needs only one root. -/
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut goal := mkConst ``True
  let mut proof := mkConst ``True.intro
  for root in auditRoots.reverse do
    let decl ← getConstInfo root
    unless decl.levelParams.isEmpty do
      throwError "Unexpected universe parameters in {root}"
    let deps ← collectAxioms root
    for dep in deps do
      unless allowed.contains dep do
        throwError "Unexpected axiom {dep} in {root}"
    logInfo m!"{root} uses {deps}"
    proof := mkApp4 (mkConst ``And.intro) decl.type goal (mkConst root) proof
    goal := mkApp2 (mkConst ``And) decl.type goal
  liftCoreM <| addDecl (.thmDecl {name := `CheckedResults, levelParams := [], type := goal, value := proof})

#print axioms CheckedResults

