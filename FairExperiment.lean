import FairNoiseLaw
import FairTrim

/-! The remaining scalar estimate is separated from all cardinality,
association, complement and rationality issues. No bound on the support
of the scalar noise is required. -/
noncomputable section
namespace Tight.Fair
open Finset DetRound Sampling Compare
variable {n r m L K : ℕ} {δ : ℝ} {c : Fin n → CodeWord r m}

structure Experiment (δ : ℝ) (L K : ℕ) (c : Fin n → CodeWord r m) where
  a : Noise
  H : ℕ
  pos : 0 < H
  width : H ≤ K * r
  moment : a.moment ≤ δ/16 * L
  lower : ∀ f : Finset (Fin n) → ℝ, Submodular f → (∀ U, 0 ≤ f U) →
    (1-δ/4)*draw (List.finRange n) (fun _ => 1/2) f ≤ a.test c H f

/-- Quantification over arbitrary codes is convenient for the analytic
estimate. The reduction below only needs the explicit greedy codes. -/
def IntegerEstimate : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ (ρ : ℝ) (L K : ℕ), 0 < ρ ∧
    ∀ (n r m : ℕ) (c : Fin n → CodeWord r m), 0 < r →
      (∀ i j, i ≠ j → ((matchSet (c i) (c j)).card : ℝ) ≤ ρ * r) →
        Nonempty (Experiment δ L K c)

namespace Experiment
variable (g : Experiment δ L K c)

abbrev Space := g.a.Raw (Axis r m) g.H
abbrev Store := Small (Axis r m) (Fin (2*g.H)) L

def output (w : g.Space) := clip L (threshold c g.H) (g.a.signal w)
def encode (w : g.Space) := save L (threshold c g.H) (g.a.signal w)
def decode : g.Store → Finset (Fin n) := restore L (threshold c g.H)

theorem decode_encode (w : g.Space) : g.decode (g.encode w) = g.output w :=
  restore_save L (threshold c g.H) _

theorem complement (w : g.Space) : g.output (g.a.flip w) = (g.output w)ᶜ := by
  unfold output
  rw [Noise.signal_flip,clip_flip L _ Fin.rev (threshold_flip c g.H)]

theorem assoc : Associated g.a.mass g.output :=
  clip_assoc L _ (threshold_mono c g.H) (g.a.signal_assoc g.pos)

theorem clipped (hd : 0 < δ) (f : Finset (Fin n) → ℝ) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U) :
    (1-δ/2)*draw (List.finRange n) (fun _ => 1/2) f ≤
      ∑ w, g.a.mass w * f (g.output w) := by
  have hl : Full (List.finRange n) := ⟨List.nodup_finRange _,fun i => List.mem_finRange i⟩
  refine clip_lower L (threshold c g.H) g.a.signal hl hd g.a.mass_nn
    (fun j => (g.a.abs_mean g.pos j).trans_le g.moment) f hf hn ?_
  exact (g.lower f hf hn).trans_eq (g.a.test_eq c g.H f)

end Experiment
end Tight.Fair
#print axioms Tight.Fair.Experiment.assoc
#print axioms Tight.Fair.Experiment.clipped
