import Release
import Lean.Util.CollectAxioms

open Lean

def checkRoots : Array Name := #[
  ``Bethe.Graph.finite_lower,
  ``Bethe.Graph.insertion,
  ``Bethe.Graph.lower_partial,
  ``Bethe.Graph.fields_comparison,
  ``Bethe.Graph.colors_fkg,
  ``Bethe.Graph.weight_lsm,
  ``Bethe.Graph.Z_pos,
  ``Bethe.Channel.support,
  ``Bethe.Channel.shared,
  ``Bethe.Channel.det,
  ``Bethe.K_bounds,
  ``Bethe.K_one,
  ``Bethe.site_bound,
  ``Bethe.Graph.k_root,
  ``Bethe.Graph.lift_B,
  ``Bethe.Graph.cover_lower,
  ``Bethe.Graph.mean_bad,
  ``Bethe.Switch.probability,
  ``Bethe.K_monge,
  ``Bethe.Fit.maximum,
  ``Bethe.Fit.exists_fit,
  ``Bethe.Graph.clear_of_girth,
  ``Bethe.Graph.gap_bounds,
  ``Bethe.Model.separator,
  ``Bethe.Model.pin_influence,
  ``Bethe.Model.law_assoc,
  ``Bethe.Model.choose_tilt,
  ``Bethe.Model.belief_mix,
  ``Bethe.opening,
  ``Bethe.Model.actual_expression,
  ``Bethe.Model.actual_le,
  ``Bethe.Model.residual_bound,
  ``Bethe.Step.budget,
  ``Bethe.Step.entropy_step,
  ``Bethe.Model.budget_bound,
  ``Bethe.Model.finite_upper,
  ``Bethe.Model.upperC_pos,
  ``Bethe.cost_scale,
  ``Bethe.Model.finite_tree,
  ``Bethe.Model.girth_bound,
  ``Bethe.Model.finite_covers,
  ``Bethe.Model.cover_inf,
  ``Bethe.Model.cover_probability,
  ``Bethe.Model.cover_L1,
  ``Bethe.K_sorted,
  ``Bethe.K_symm,
  ``Bethe.Fit.unique,
  ``Bethe.tendsto_K,
  ``Bethe.tendsto_send,
  ``Bethe.Model.maximum,
  ``Bethe.Model.Optimizer.stationary,
  ``Bethe.Model.Optimizer.interior,
  ``Bethe.Model.Optimizer.bp,
  ``Bethe.Model.Optimizer.spin,
  ``Bethe.Model.independent,
  ``Bethe.Model.bridge_field,
  ``Bethe.Model.exact_star,
  ``Bethe.Model.conditional_law,
  ``Bethe.Step.separator_cov,
  ``Bethe.g_diff,
  ``Bethe.g_strict,
  ``Bethe.g_elastic,
  ``Bethe.g_contract,
  ``Bethe.spread_limit,
  ``Bethe.Model.good_mean,
  ``Bethe.Model.mean_bracket,
  ``Bethe.Model.Pcurve_diff,
  ``Bethe.Model.integrated,
  ``Bethe.Model.degree_free,
  ``Bethe.Model.girth_free
]

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for root in checkRoots do
    let deps ← collectAxioms root
    for dep in deps do
      unless allowed.contains dep do
        throwError "Unexpected axiom {dep} in {root}"
    logInfo m!"{root} uses {deps}"
