import Planting
import Lean.Util.CollectAxioms

open Lean

def checkRoots : Array Name := #[
  ``Occupy.Planting.on_avoid,
  ``Occupy.Planting.square_pgf,
  ``Occupy.Planting.cut_activity,
  ``Occupy.Planting.spacing_error,
  ``Occupy.Planting.conditional_pgf,
  ``Occupy.Planting.estimate_eq,
  ``Occupy.Planting.estimate_limit,
  ``Occupy.Planting.sq_add_le,
  ``Occupy.Planting.scaled_eq,
  ``Occupy.Planting.estimate_error,
  ``Occupy.Planting.close_scaled,
  ``Occupy.Planting.estimate_close,
  ``Occupy.Planting.rms_sq,
  ``Occupy.Planting.rms_sub,
  ``Occupy.Planting.scaled_limit,
  ``Occupy.Planting.conditioned_limit,
  ``Occupy.Planting.offset_control,
  ``Occupy.Planting.offset_limit,
  ``Occupy.Statement.socket_nonneg,
  ``Occupy.Statement.density_nonneg,
  ``Occupy.Statement.planting_eq,
  ``Occupy.Statement.avgZ_eq,
  ``Occupy.Statement.density_eq,
  ``Occupy.Statement.positive_support,
  ``Occupy.Statement.small_scaled,
  ``Occupy.Statement.small_normalized,
  ``Occupy.Statement.small_density,
  ``Occupy.Statement.second_moment,
  ``Occupy.Statement.cauchy_event,
  ``Occupy.Statement.lower_event,
  ``Occupy.Statement.contiguous,
  ``Occupy.Statement.density_norm,
  ``Occupy.Statement.log_tight,
  ``Occupy.Statement.common_proxy,
  ``Occupy.Statement.jointly_admissible,
  ``Occupy.Statement.common_fluctuations,
  ``Occupy.Statement.tv_limit,
  ``Occupy.Statement.signed_event,
  ``Occupy.Statement.tv_max,
  ``Occupy.Statement.ratio_limit,
  ``Occupy.Statement.compatible_eq,
  ``Occupy.Statement.pair_numerator,
  ``Occupy.Statement.pair_eq,
  ``Occupy.Statement.pair_nn,
  ``Occupy.Statement.weighted_pair,
  ``Occupy.Statement.signed_sum,
  ``Occupy.Statement.factor_freq,
  ``Occupy.Statement.site_le,
  ``Occupy.Statement.typical_pairs,
  ``Occupy.Statement.conditional_pairs,
  ``Occupy.Statement.second_formula,
  ``Occupy.Statement.planting,
  ``Occupy.Statement.same_instance,
  ``Occupy.Statement.typical,
  ``Occupy.Dual.row_mem,
  ``Occupy.Dual.digits,
  ``Occupy.Dual.two_values,
  ``Occupy.Dual.swaps,
  ``Occupy.Dual.four,
  ``Occupy.Dual.touches,
  ``Occupy.Dual.no_two_implies_simple,
  ``Occupy.Dual.no_four,
  ``Occupy.Dual.no_duplicates,
  ``Occupy.Dual.sees_out,
  ``Occupy.Dual.sees_back,
  ``Occupy.Dual.twins,
  ``Occupy.Dual.twins_iff,
  ``Occupy.Dual.mem_retained,
  ``Occupy.Dual.retain_sub,
  ``Occupy.Dual.keep_spaced,
  ``Occupy.Dual.mass_limit,
  ``Occupy.Dual.retained_ne,
  ``Occupy.Dual.pass,
  ``Occupy.Dual.restrict_av,
  ``Occupy.Dual.restrict_mul,
  ``Occupy.Dual.trimmed,
  ``Occupy.Dual.retain_tilt,
  ``Occupy.Dual.rescale_eq,
  ``Occupy.Dual.retain_close,
  ``Occupy.Dual.bounded_trim,
  ``Occupy.Dual.retained_law,
  ``Occupy.Dual.mem_families,
  ``Occupy.Dual.mem_matrix,
  ``Occupy.Dual.pack_reg,
  ``Occupy.Dual.pack_iff,
  ``Occupy.Dual.pack_mem,
  ``Occupy.Dual.reg_sub,
  ``Occupy.Dual.subedges_injective,
  ``Occupy.Dual.factor_count,
  ``Occupy.Dual.row_incidence,
  ``Occupy.Dual.incidence_injective,
  ``Occupy.Dual.pack_incidence,
  ``Occupy.Dual.names,
  ``Occupy.Dual.matrix_sum,
  ``Occupy.Dual.wire_sum,
  ``Occupy.Dual.forget,
  ``Occupy.Dual.factors_eq,
  ``Occupy.Dual.counts_eq,
  ``Occupy.Dual.average_eq,
  ``Occupy.Dual.events_eq,
  ``Occupy.Dual.order_ne,
  ``Occupy.Dual.along,
  ``Occupy.Dual.on_orders,
  ``Occupy.Dual.sample,
  ``Occupy.Dual.drift_two,
  ``Occupy.Dual.first_mean,
  ``Occupy.Dual.below,
  ``Occupy.Dual.above,
  ``Occupy.Statement.dual_factors,
  ``Occupy.Dual.estimate_fourth,
  ``Occupy.Dual.retain_energy,
  ``Occupy.Dual.retained_second,
  ``Occupy.Dual.count_at,
  ``Occupy.Dual.wire_factors,
  ``Occupy.Dual.observed_eq,
  ``Occupy.Dual.always,
  ``Occupy.Dual.dual_second,
  ``Occupy.Dual.dual_estimate,
  ``Occupy.Dual.joint_orders,
  ``Occupy.Dual.compare,
  ``Occupy.Dual.dual_same,
  ``Occupy.Dual.planted_rw,
  ``Occupy.Dual.rel_nn,
  ``Occupy.Dual.rel_norm,
  ``Occupy.Dual.dual_small,
  ``Occupy.Dual.dual_contiguous,
  ``Occupy.Dual.dual_log_tight,
  ``Occupy.Dual.dual_tv,
  ``Occupy.Dual.dual_ratio,
  ``Occupy.Dual.subedges_mem,
  ``Occupy.Dual.image_possible,
  ``Occupy.Dual.sum_possible,
  ``Occupy.Dual.subedges_hit,
  ``Occupy.Dual.off_subedges,
  ``Occupy.Dual.compatible_adj,
  ``Occupy.Dual.pack_size,
  ``Occupy.Dual.over_pairs,
  ``Occupy.Dual.marginal,
  ``Occupy.Dual.over_edges,
  ``Occupy.Statement.dual_planting,
  ``Occupy.Statement.dual_same_instance
]

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for root in checkRoots do
    let deps ← collectAxioms root
    for dep in deps do
      unless allowed.contains dep do
        throwError "Unexpected axiom {dep} in {root}"
    logInfo m!"{root} uses {deps}"

#check Occupy.Statement.socket_nonneg
#check Occupy.Statement.density_nonneg
#check Occupy.Statement.planting_eq
#check Occupy.Statement.avgZ_eq
#check Occupy.Statement.density_eq
#check Occupy.Statement.positive_support
#check Occupy.Statement.small_scaled
#check Occupy.Statement.small_normalized
#check Occupy.Statement.small_density
#check Occupy.Statement.second_moment
#check Occupy.Statement.cauchy_event
#check Occupy.Statement.lower_event
#check Occupy.Statement.contiguous
#check Occupy.Statement.density_norm
#check Occupy.Statement.log_tight
#check Occupy.Statement.common_proxy
#check Occupy.Statement.jointly_admissible
#check Occupy.Statement.common_fluctuations
#check Occupy.Statement.tv_limit
#check Occupy.Statement.signed_event
#check Occupy.Statement.tv_max
#check Occupy.Statement.ratio_limit
#check Occupy.Statement.compatible_eq
#check Occupy.Statement.pair_numerator
#check Occupy.Statement.pair_eq
#check Occupy.Statement.pair_nn
#check Occupy.Statement.weighted_pair
#check Occupy.Statement.signed_sum
#check Occupy.Statement.factor_freq
#check Occupy.Statement.site_le
#check Occupy.Statement.typical_pairs
#check Occupy.Statement.conditional_pairs
#check Occupy.Statement.second_formula
#check Occupy.Statement.planting
#check Occupy.Statement.same_instance
#check Occupy.Statement.typical
#check Occupy.Statement.dual_factors
#check Occupy.Statement.dual_planting
#check Occupy.Statement.dual_same_instance
