import LiftApprox
import Results

/-! 将已证的光滑逼近代回现有定理，保留其余尚未解决的前提。 -/
namespace Tight
open Certificate Match Hardness
variable {State G : Type*} {d : Grid.Scheme State G} {D R : Family}

theorem Lift.grid_of_fine (grids : Lift.Fine d) : Grid.Lift d scores :=
  Lift.of_estimates grids Lift.approx_scores

theorem prepared_of_fine (grids : Lift.Fine d) {ε : ℝ} (he : 0 < ε) :
    ∃ (η : ℚ) (gs : List G), 0 < (η:ℝ) ∧ (η:ℝ) < 1/4 ∧
      gs.length = Grid.rounds η ∧ Grid.Good d η (C - η) d.initial gs ∧
      ∀ V out : ℝ, 0 ≤ V →
        (Algorithm.Det gs.length η (C - η) V out ∨
         Algorithm.Rand gs.length η (C - η) V out) → (C - ε)*V ≤ out :=
  prepared_guarantee grids Lift.approx_scores he

theorem lower_of_fine (grids : Lift.Fine d)
    (det : Implements d Algorithm.Det D) (rand : Implements d Algorithm.Rand R)
    {ε : ℝ} (he : 0 < ε) :
    C - ε ∈ ratios D ∧ C - ε ∈ ratios R :=
  Tight.lower grids Lift.approx_scores det rand he

theorem common_of_fine (grids : Lift.Fine d)
    (det : Implements d Algorithm.Det D) (rand : Implements d Algorithm.Rand R)
    (dpoly : ratios D ⊆ poly) (rpoly : ratios R ⊆ poly) :
    IsLUB (ratios D) C ∧ IsLUB (ratios R) C ∧ IsLUB poly C :=
  Tight.common grids Lift.approx_scores det rand dpoly rpoly

end Tight

#check Tight.Lift.approx_scores
#print axioms Tight.Lift.approx_scores
#print axioms Tight.Lift.grid_of_fine
#print axioms Tight.prepared_of_fine
#print axioms Tight.lower_of_fine
#print axioms Tight.common_of_fine
