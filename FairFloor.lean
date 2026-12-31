import FairFloorPayoff
import FairRobustAssoc

/-! Rounding a symmetric real fair law to a rational fair layer costs
two extra labels, independently of the denominator of the weight grid. -/
namespace Tight.Fair
open Finset Sampling Compare DetRound
variable {I Ω : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
    {l : List I} {p : Ω → ℝ} {Z : Ω → Finset I} {δ : ℝ}

theorem rational_layer (hl : Full l) (hd : 0 < δ) (hd' : δ < 1)
    (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1) (e : Ω ≃ Ω)
    (he : ∀ w, p (e w) = p w) (hz : ∀ w, Z (e w) = (Z w)ᶜ)
    (ha : Associated p Z)
    (hlow : ∀ f : Finset I → ℝ, Submodular f → (∀ U, 0 ≤ f U) →
      (1-δ/2)*draw l (fun _ => 1/2) f ≤ ∑ w, p w * f (Z w)) :
    ∃ q : Ω → ℚ, Layer l δ (robustMass q) (robustSet Z) := by
  have hb : 0 < δ/4 := by positivity
  have hb' : δ/4 < 1 := by linarith only [hd']
  obtain ⟨q,hs,hq,hu,hr⟩ := paired_weights hp e he hb hb'
  have hsum : ∑ o, q o ≤ 1 := by exact_mod_cast robust_subprob ht hb.le hu
  exact ⟨q,robustMass_nn hq hsum,robustMass_total q,robust_half e hs hz,
    robust_assoc hp ht ha hb hb' hq hu hr,
    fun f hf hn => robust_lower hl hd hd' ht hu hr hf hn (hlow f hf hn)⟩

end Tight.Fair
#print axioms Tight.Fair.rational_layer
