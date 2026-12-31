import FairFine
import FairBallCost
import FairLevelsClosed
import FairChordIntegral
import WalkCounts

/-! Checks for the deterministic rounding implementation and the
conditional polynomial-query results. The printed definitions make the
remaining analytic hypothesis visible alongside the theorem signatures. -/

#check Tight.GridRound.round_safe
#check Tight.GridRound.value_calls
#check Tight.GridRound.independence_calls
#check Tight.Final.walkSet_spec
#check Tight.Final.walk_bound
#check Tight.Fair.Noise.test_coarse
#check Tight.Fair.integer_grid
#print Tight.Fair.FineEstimate
#print Tight.Fair.IntegerEstimate
#print Tight.Fair.Experiment
#print Tight.Fair.Noise.test
#check Tight.Exec.DetOuter.attain_of_integer
#check Tight.Exec.DetOuter.common_of_fine

#print axioms Tight.GridRound.walk_safe
#print axioms Tight.GridRound.advance_safe
#print axioms Tight.GridRound.round_pure
#print axioms Tight.GridRound.round_safe
#print axioms Tight.GridRound.major_cost
#print axioms Tight.GridRound.value_calls
#print axioms Tight.GridRound.independence_calls
#print axioms Tight.FiniteLP.Stage.grid_start
#print axioms Tight.FiniteLP.Stage.walkBest_safe
#print axioms Tight.FiniteLP.Stage.major_walkData
#print axioms Tight.Final.walkSet_spec
#print axioms Tight.Final.walk_attain
#print axioms Tight.Final.walk_bound
#print axioms Tight.Fair.exists_codeVec
#print axioms Tight.Fair.Ball.grid_visits
#print axioms Tight.Fair.bias_closed
#print axioms Tight.Fair.Layer.lower_step
#print axioms Tight.Fair.Layer.shared_mean
#print axioms Tight.Fair.shared_assoc
#print axioms Tight.Fair.sharedSetQ_eq
#print axioms Tight.FiniteLP.Stage.fairCoupled
#print axioms Tight.Fair.integral_chord
#print axioms Tight.Fair.prefix_minorant
#print axioms Tight.Fair.cut_loss
#print axioms Tight.Fair.coarse_loss
#print axioms Tight.Fair.Noise.test_coarse
#print axioms Tight.Fair.clip_lower
#print axioms Tight.Fair.restore_save
#print axioms Tight.Fair.small_major
#print axioms Tight.Fair.robust_assoc
#print axioms Tight.Fair.rational_layer_finite
#print axioms Tight.Fair.Experiment.layer_grid
#print axioms Tight.Fair.integer_grid
#print axioms Tight.Fair.integer_of_fine
#print axioms Tight.Exec.DetOuter.common_of_fair
#print axioms Tight.Exec.DetOuter.attain_of_integer
#print axioms Tight.Exec.DetOuter.common_of_integer
#print axioms Tight.Exec.DetOuter.common_of_fine
#print axioms Tight.Final.rand_common
#print axioms Tight.partition_upper
