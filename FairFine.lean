import FairCoarse
import FairInteger

/-! Arbitrarily fine integer scores can be rounded to a coarse law before
the tail truncation. Only a lower estimate for the fine scores is needed.
The statements in this file do not assume any bound on the number of
fine lattice sites, or that individual fine scores have rational weights. -/
namespace Tight.Fair
open Sampling Compare

def FineEstimate : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ (ρ B : ℝ) (K : ℕ), 0 < ρ ∧
    ∀ (n r m : ℕ) (c : Fin n → CodeWord r m), 0 < r →
      (∀ i j, i ≠ j → ((matchSet (c i) (c j)).card : ℝ) ≤ ρ * r) →
      ∃ (H Q : ℕ) (a : Noise), 0 < H ∧ 0 < Q ∧ H ≤ K*r ∧
        4*Real.sqrt r/H ≤ δ/8 ∧ a.moment/Q ≤ B ∧
        ∀ f : Finset (Fin n) → ℝ, Submodular f → (∀ U, 0 ≤ f U) →
          (1-δ/8)*draw (List.finRange n) (fun _ => 1/2) f ≤ a.test c (Q*H) f

theorem integer_of_fine (h : FineEstimate) : IntegerEstimate := by
  intro δ hd hd'
  obtain ⟨ρ,B,K,hρ,hs⟩ := h δ hd hd'
  let L := ⌈B/(δ/16)⌉₊
  have hL : B ≤ δ/16 * L := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < δ/16)).mp (Nat.le_ceil _)
  refine ⟨ρ,L,K,hρ,?_⟩
  intro n r m c hr hover
  obtain ⟨H,Q,a,hH,hQ,hw,herr,hm,hl⟩ := hs n r m c hr hover
  obtain ⟨b,e,he,hv⟩ := a.recode_coarse hQ
  refine ⟨⟨b,H,hH,hw,(Noise.moment_coarse he hv hQ).trans_le (hm.trans hL),?_⟩⟩
  intro f hf hn
  have hu : 0 ≤ draw (List.finRange n) (fun _ => 1/2) f := draw_nonneg hn half_prob
  refine le_trans ?_ (Noise.test_coarse he hv hQ hH c hf hn)
  linarith only [hl f hf hn,mul_le_mul_of_nonneg_right herr hu]

end Tight.Fair

namespace Tight.Exec.DetOuter
open Tight.Fair

theorem common_of_fine (h : FineEstimate) :
    IsLUB (Match.ratios family) Certificate.C ∧ IsLUB Hardness.poly Certificate.C :=
  common_of_integer (integer_of_fine h)

end Tight.Exec.DetOuter
#print axioms Tight.Fair.integer_of_fine
#print axioms Tight.Exec.DetOuter.common_of_fine
