import FairStabilityParams
import FairLevels

/-! The stability estimate holds for each value of the shared threshold. -/
namespace Tight.FiniteLP.Stage
open Tight.Sampling Tight.Compare Tight.Fair
variable (s : Stage) {n k N : ℕ} (u : Point (Fin n))
    {x : Fin n → ℝ} {δ : ℝ} {l : List (Fin n)} {f : Finset (Fin n) → ℝ}

theorem fair_bias (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hx : s.nodeAllowed u x) (hb : (1:ℝ)/2^k ≤ (s.a:ℝ)/2)
    (hδ : δ ≤ 1)
    (hcost : 1-(s.ζ:ℝ) ≤ (1-δ)^k * (1-(1/2^k)/((s.a:ℝ)/2))^2)
    (t : Fin N) :
    (1-(s.ζ:ℝ))*draw l x f ≤ (1-δ)^k * draw l (fun i => Tight.Fair.bias k (x i) t) f := by
  refine s.fair_stable u hl hf hn hx (fun i => bias_unit k (x i) t) hb ?_
    (fun i => bias_error k t (s.nodeAllowed_prob u hx i)) hδ hcost
  exact fun i hi => by simp [hi]

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.fair_bias
