import Capacity

/- The physical statements -/
#print axioms Capacity.MAC.joint_coding
#print axioms Capacity.MAC.joint_compound
#print axioms Capacity.MAC.explicit_region
#print axioms Capacity.DMC.common_sequence
#print axioms Capacity.DMC.learned_sequence
#print axioms Capacity.DMC.capacity_sequence
#print axioms Capacity.DMC.endpoint_sequence
#print axioms Capacity.MAC.cut_entropy
#print axioms Capacity.MAC.Design.rate_entropy
#print axioms Capacity.MAC.Coupled.bounds
#print axioms Capacity.MAC.capacity_sequence
#print axioms Capacity.MAC.compound_region
#print axioms Capacity.MAC.Coupled.prefix_size
#print axioms Capacity.MAC.Family.wires
#print axioms Capacity.MAC.CoupledSequence.common

/- The local inequality -/
#print axioms Capacity.entropy_series
#print axioms Capacity.parity
#print axioms Capacity.strict_parity
#print axioms Capacity.Row.post_sq
#print axioms Capacity.Row.stable
#print axioms Capacity.Ch.view_law
#print axioms Capacity.Ch.view_entropy
#print axioms Capacity.Row.actual_marginal
#print axioms Capacity.Row.actual_correlation
#print axioms Capacity.Row.parity_check
#print axioms Capacity.Row.equality_case

/- The variational identity -/
#print axioms Capacity.Layout.cut_entropy
#print axioms Capacity.Layout.subset
#print axioms Capacity.Ch.joint_identity
#print axioms Capacity.Row.total_correlation
#print axioms Capacity.Layout.siteCheckEdge_eq
#print axioms Capacity.Layout.Fixed.accounting
#print axioms Capacity.Layout.point_cost
#print axioms Capacity.Layout.optimum
#print axioms Capacity.Layout.entropy_maximum
#print axioms Capacity.Example.cuts
#print axioms Capacity.Example.relative_cost
#print axioms Capacity.Example.margin
#print axioms Capacity.Example.noiseless
#print axioms Capacity.Example.invisible
#print axioms Capacity.Example.stalled
#print axioms Capacity.Example.stalled_replies
#print axioms Capacity.Resolution.Same.context
#print axioms Capacity.Layout.Progressive.value_lim
#print axioms Capacity.Layout.Progressive.entropy_lim
#print axioms Capacity.Layout.Progressive.lower
#print axioms Capacity.Layout.Progressive.Endpoint.value
#print axioms Capacity.Layout.complete_optimum

/- The finite wave -/
#print axioms Capacity.Ch.mixed
#print axioms Capacity.Layout.site_change
#print axioms Capacity.Layout.check_change
#print axioms Capacity.Layout.budget
#print axioms Capacity.Profile.shift
#print axioms Capacity.Profile.prefix_bound
#print axioms Capacity.Layout.discrepancy
#print axioms Capacity.Layout.potential
#print axioms Capacity.SiteData.bound
#print axioms Capacity.saturation
#print axioms Capacity.Layout.propagate
#print axioms Capacity.Layout.decay
#print axioms Capacity.Layout.tree_bound
#print axioms Capacity.Layout.shift_bound
#print axioms Capacity.Layout.local_bound
#print axioms Capacity.local_mac
#print axioms Capacity.Ch.Z_entropy
#print axioms Capacity.Layout.ring_entry
#print axioms Capacity.Layout.improve

/- The binary graph and decoder -/
#print axioms Capacity.Lift.away
#print axioms Capacity.Lift.apart
#print axioms Capacity.Lift.size
#print axioms Capacity.Cover.in_branch
#print axioms Capacity.Lift.finite_lift
#print axioms Capacity.Layout.palette_count
#print axioms Capacity.Net.reverse_forward
#print axioms Capacity.Net.forward_reverse
#print axioms Capacity.Net.visible_slots
#print axioms Capacity.Net.hidden_slots
#print axioms Capacity.Net.different_sites
#print axioms Capacity.Net.index_inj
#print axioms Capacity.Net.row_weight
#print axioms Capacity.Net.visible_weight
#print axioms Capacity.Net.hidden_weight
#print axioms Capacity.Net.regular
#print axioms Capacity.Binary.exists_generator
#print axioms Capacity.Binary.Generator.exact_range
#print axioms Capacity.Net.Code.short_iff
#print axioms Capacity.Net.Code.side_equal
#print axioms Capacity.Net.Code.exact_range
#print axioms Capacity.Net.Code.unique
#print axioms Capacity.Net.Code.graph
#print axioms Capacity.BP.binary_rule
#print axioms Capacity.BP.single_rule
#print axioms Capacity.Net.Code.factor_unary
#print axioms Capacity.Net.Code.message_rule
#print axioms Capacity.Net.Code.belief_rule
#print axioms Capacity.Net.compatible_iff
#print axioms Capacity.Net.enough

/- The tree experiment and block bound -/
#print axioms Capacity.Ch.observe_row
#print axioms Capacity.Ch.marked_site
#print axioms Capacity.Cover.select
#print axioms Capacity.Cover.check_sim
#print axioms Capacity.Cover.site_sim
#print axioms Capacity.Net.exact_tree
#print axioms Capacity.Net.exact_edge
#print axioms Capacity.Net.block_bound
#print axioms Capacity.Net.total_bound
#print axioms Capacity.Ch.mistake_anti
#print axioms Capacity.Net.Reveal.refines
#print axioms Capacity.Net.Reveal.exact_tree
#print axioms Capacity.Ch.full_site
#print axioms Capacity.Net.Reveal.restore
#print axioms Capacity.Net.Reveal.posterior_law
#print axioms Capacity.Net.Reveal.per_edge
#print axioms Capacity.Net.Reveal.no_worse
#print axioms Capacity.Net.Reveal.full_bound
#print axioms Capacity.Net.random_code
#print axioms Capacity.Net.tree_law

/- Selecting a common code -/
#print axioms Capacity.Ch.gain_input
#print axioms Capacity.Ch.gain_dominated
#print axioms Capacity.Freq.ceiling
#print axioms Capacity.Freq.upward_le
#print axioms Capacity.Freq.induced
#print axioms Capacity.Net.count_grid
#print axioms Capacity.Ch.compressed_gain
#print axioms Capacity.Net.rounded_meets
#print axioms Capacity.Net.mean_risk
#print axioms Capacity.Net.universal
#print axioms Capacity.Net.ensemble
#print axioms Capacity.Plan.size_low
#print axioms Capacity.Plan.size_high
#print axioms Capacity.Plan.reliable
#print axioms Capacity.MAC.cut_map
#print axioms Capacity.MAC.cut_block
#print axioms Capacity.MAC.cut_many
#print axioms Capacity.MAC.choose_shape
#print axioms Capacity.MAC.Family.channel
#print axioms Capacity.MAC.Family.error_eq
#print axioms Capacity.MAC.Family.finite
#print axioms Capacity.MAC.Family.typical
#print axioms Capacity.MAC.achieve
#print axioms Capacity.MAC.Family.grows
#print axioms Capacity.MAC.Family.rapid
#print axioms Capacity.MAC.Family.rates

/- Training and robustness -/
#print axioms Capacity.Training.tail
#print axioms Capacity.Training.estimation
#print axioms Capacity.Net.Code.locality
#print axioms Capacity.Net.Code.mismatch
#print axioms Capacity.Net.Code.trained
#print axioms Capacity.MAC.Family.pilot_law
#print axioms Capacity.MAC.Family.learned_error
#print axioms Capacity.MAC.Family.learning
#print axioms Capacity.MAC.Family.simultaneous
#print axioms Capacity.MAC.Family.overhead_poly
#print axioms Capacity.MAC.Family.fraction
#print axioms Capacity.MAC.Family.pilot_rates
#print axioms Capacity.MAC.Family.learn_rapid

/- Precision, circuits and programs -/
#print axioms Capacity.Net.posterior_int
#print axioms Capacity.Net.Code.integer_receiver
#print axioms Capacity.Net.unroll
#print axioms Capacity.Net.posterior_cost
#print axioms Capacity.MAC.Family.integer_read
#print axioms Capacity.MAC.Family.circuit
#print axioms Capacity.MAC.Family.near
#print axioms Capacity.MAC.Family.write_circuit
#print axioms Capacity.MAC.Family.write_quadratic
#print axioms Capacity.MAC.Family.row_degree
#print axioms Capacity.MAC.Family.total_edges
#print axioms Capacity.MAC.Coupled.Certified.wires
#print axioms Capacity.MAC.Family.learned_integer
#print axioms Capacity.MAC.Family.learned_circuit
#print axioms Capacity.MAC.Family.learn_near
#print axioms Capacity.MAC.Coupled.Certified.encoder
#print axioms Capacity.MAC.Coupled.Certified.decoder
#print axioms Capacity.MAC.Coupled.Both.encoder
#print axioms Capacity.MAC.Coupled.Both.decoder
#print axioms Capacity.Logic.realize
#print axioms Capacity.MAC.Coupled.Certified.programs
#print axioms Capacity.MAC.Coupled.Both.programs

/- The converse, diagonal argument and single sender -/
#print axioms Capacity.MAC.shrink
#print axioms Capacity.MAC.Below.degree
#print axioms Capacity.MAC.finite_converse
#print axioms Capacity.MAC.converse
#print axioms Capacity.MAC.attain
#print axioms Capacity.MAC.region
#print axioms Capacity.MAC.diagonal
#print axioms Capacity.MAC.universal
#print axioms Capacity.MAC.full_region
#print axioms Capacity.MAC.both_sequence
#print axioms Capacity.Ch.has_max
#print axioms Capacity.DMC.compound
#print axioms Capacity.DMC.capacity
#print axioms Capacity.DMC.endpoint

