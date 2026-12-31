import Results
import MatroidRun

/-! Reproduce the public statements and inspect their dependencies.
    The hypotheses are part of the printed types. -/
#check Tight.partition_upper
#check Tight.upper
#check Tight.excludes
#check Tight.bracket
#check Tight.MatroidRun.guarantee
#check Tight.Algorithm.randomized
#check Tight.prepared_guarantee
#check Tight.lower
#check Tight.common
#check Tight.NumericLimit.upper

#print axioms Tight.partition_upper
#print axioms Tight.upper
#print axioms Tight.excludes
#print axioms Tight.bracket
#print axioms Tight.MatroidRun.guarantee
#print axioms Tight.Algorithm.randomized
#print axioms Tight.prepared_guarantee
#print axioms Tight.lower
#print axioms Tight.common
#print axioms Tight.NumericLimit.upper
#print axioms Tight.Certificate.glb
#print axioms Tight.Certificate.le_half
#print axioms Tight.Certificate.common_group
#print axioms Tight.Polynomial.estimates
#print axioms Tight.Step.exists_scalar
#print axioms Tight.Smoothing.R_bounds
#print axioms Tight.Smoothing.cut_exists
#print axioms Tight.Smoothing.Data.gap
#print axioms Tight.Smoothing.Data.first_gap
#print axioms Tight.Hessian.cutoff_dr
#print axioms Tight.Certificate.realize
#print axioms Tight.flatten_all
#print axioms Tight.Hardness.Flat.score_lower
#print axioms Tight.Partition.partition_matroid
#print axioms Tight.Partition.partition_iff
#print axioms Tight.Partition.valid_on_subsets
#print axioms Tight.Blocks.fixed_query
#print axioms Tight.Concentration.many
#print axioms Tight.Adaptive.randomized_transfer
#print axioms Tight.Hardness.Flat.hard_at
#print axioms Tight.Hardness.Flat.hard_family
#print axioms Tight.Exponent.no_polynomial_eval_bound
#print axioms Tight.Compare.deterministic_pass
#print axioms Tight.Compare.randomized_pass
#print axioms Tight.Compare.deterministic_average
#print axioms Tight.Compare.randomized_average
#print axioms Tight.Compare.omitted_bands
#print axioms Tight.Compare.prefix_sandwich
#print axioms Tight.Compare.witness_deterministic
#print axioms Tight.Compare.witness_randomized
#print axioms Tight.Compare.local_search
#print axioms Tight.Sampling.history_pairing
#print axioms Tight.Sampling.Rounded.bound
#print axioms Tight.Sampling.sampled_bound
#print axioms Tight.Greedy.optimal
#print axioms Tight.Greedy.hull_optimal
#print axioms Tight.Outer.stop
#print axioms Tight.Outer.project_spec
#print axioms Tight.Outer.Run.budget
#print axioms Tight.Driver.guarantee
#print axioms Tight.MatroidRun.full_domain
#print axioms Tight.Algorithm.random_bound
#print axioms Tight.Algorithm.deterministic
#print axioms Tight.Cost.Calls.value_queries
#print axioms Tight.Cost.cap_failure
#print axioms Tight.Grid.prepare
#print axioms Tight.Balance.exact_balance
#print axioms Tight.Lift.of_estimates
#print axioms Tight.fixed_scheme
#print axioms Tight.Match.same_floors
#print axioms Tight.NumericLimit.chi_limit
#print axioms Tight.NumericLimit.finite_upper
#print axioms FourTests.optimum
#print axioms RatioBounds.betaBounds
