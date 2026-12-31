import FairMarginal
import FairStabilityBias
import DetIndependent

/-! The same shift works for all prescribed node vectors, including boosted
coordinates. The conditional lower bound is valid for every shift. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Tight.Sampling Tight.Compare Tight.Fair
variable {n k : ℕ} {Ω : Type} [Fintype Ω] {μ : Ω → ℚ} {Z : Ω → Finset (Fin n)}
    {δ : ℝ} (s : Stage) (u : Point (Fin n))

theorem shared_lower (h : Layer (List.finRange n) δ μ Z)
    (hb : (1:ℝ)/2^k ≤ (s.a:ℝ)/2) (hδ : δ ≤ 1)
    (hc : 1-(s.ζ:ℝ) ≤ (1-δ)^k * (1-(1/2^k)/((s.a:ℝ)/2))^2)
    {x : Fin n → ℝ} (hx : s.nodeAllowed u x)
    (f : Finset (Fin n) → ℝ) (hf : Submodular f) (hn : ∀ T, 0 ≤ f T) :
    (1-(s.ζ:ℝ))*draw (List.finRange n) x f ≤
      ∑ w, (sharedMass s.levelDen k μ w:ℝ)*f (sharedSet k Z x w) := by
  have hl : Full (List.finRange n) := ⟨List.nodup_finRange _,fun i => List.mem_finRange i⟩
  let b := (1-(s.ζ:ℝ))*draw (List.finRange n) x f
  have hz := s.levelDen_pos
  have he : b = 1/(s.levelDen:ℝ) * ∑ _ : Fin s.levelDen, b := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
      one_div_mul_cancel (show (s.levelDen:ℝ) ≠ 0 by positivity),one_mul]
  rw [sum_shared μ k (fun w => f (sharedSet k Z x w))]
  apply he.trans_le
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) (by positivity)
  exact (s.fair_bias u hl hf hn hx hb hδ hc t).trans (h.lower_step hl hδ k x t f hf hn)

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.shared_lower
