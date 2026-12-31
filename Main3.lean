import Upper
import Matching
import Lift
import Sampling

/-!
# The two sides of Theorem 2
The upper bound is proved in Upper.lean. The remaining inputs to the lower
bound are visible in the statement of lower. The equality additionally needs
the ordinary model inclusions.
-/
namespace Tight
open Certificate Match Hardness

variable {State G : Type*} {d : Grid.Scheme State G} {D R : Family}

/-- Conditional Theorem 2(i). Accuracy is arbitrary; the endpoint is not assumed attained. -/
theorem lower (grids : Lift.Fine d) (approx : Lift.Approx scores)
    (det : Implements d Algorithm.Det D) (rand : Implements d Algorithm.Rand R)
    {ε : ℝ} (he : 0 < ε) :
    C - ε ∈ ratios D ∧ C - ε ∈ ratios R :=
  Match.lower flatten_all (Lift.of_estimates grids approx) det rand he

/-- Conditional common threshold, and the separate, unconditional query obstruction. -/
theorem common (grids : Lift.Fine d) (approx : Lift.Approx scores)
    (det : Implements d Algorithm.Det D) (rand : Implements d Algorithm.Rand R)
    (dpoly : ratios D ⊆ poly) (rpoly : ratios R ⊆ poly) :
    IsLUB (ratios D) C ∧ IsLUB (ratios R) C ∧ IsLUB poly C :=
  Match.matched flatten_all (Lift.of_estimates grids approx) det rand dpoly rpoly

end Tight

#print axioms Tight.upper
#print axioms Tight.excludes
#print axioms Tight.C_lower
#print axioms Tight.lower
#print axioms Tight.common
