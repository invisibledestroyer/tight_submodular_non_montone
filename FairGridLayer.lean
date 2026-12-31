import FairExperiment
import FairPair
import FairFloorFinite

/-! Compress the real law first. Pairing a stored set with its complement
lets us round equal probabilities together, even if the encoding itself
does not commute with complementation. -/
noncomputable section
namespace Tight.Fair.Experiment
open Finset DetRound Sampling Compare
variable {n r m L K : ℕ} {δ : ℝ} {c : Fin n → CodeWord r m}
    (g : Experiment δ L K c)

abbrev Label := g.Store × Bool
abbrev Atoms := g.Label ⊕ Bool
def fieldSet := robustSet (pairSet g.decode)
def denom := robustDen δ (Fintype.card g.Label)

theorem paired_eval (f : Finset (Fin n) → ℝ) :
    (∑ v, pairMass g.a.mass g.encode v * f (pairSet g.decode v)) =
      ∑ w, g.a.mass w * f (g.output w) :=
  pair_eval g.encode g.decode g.decode_encode g.a.flip g.a.mass_flip g.complement f

theorem layer_grid (hd : 0 < δ) (hd' : δ < 1) :
    ∃ p : g.Atoms → ℚ, Layer (List.finRange n) δ p g.fieldSet ∧
      ∀ v, (p v).den ∣ g.denom := by
  have hl : Full (List.finRange n) := ⟨List.nodup_finRange _,fun i => List.mem_finRange i⟩
  have h := rational_layer_finite hl hd hd'
    (pair_nn g.a.mass_nn g.encode) (pair_total (g.a.mass_total g.pos) g.encode)
    pairFlip (pair_mass_flip g.a.mass g.encode) (pair_set_flip g.decode)
    (assoc_of_law g.assoc g.paired_eval)
    (fun f hf hn => (g.clipped hd f hf hn).trans_eq (g.paired_eval f).symm)
  obtain ⟨q,hq,_,hr⟩ := h
  exact ⟨robustMass q,hq,hr⟩

end Tight.Fair.Experiment
#print axioms Tight.Fair.Experiment.layer_grid
