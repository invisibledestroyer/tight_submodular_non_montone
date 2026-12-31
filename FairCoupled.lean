import FairLower
import FairBitsQ
import WalkCandidate

/-! The fair-bit sampler is the only sampler input to the entire pass.
The upper estimate follows from association by successively detaching
all coordinates. It does not require a second approximation hypothesis. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Tight.Sampling Tight.Compare Tight.Fair
variable {n k : ℕ} {Ω : Type} [Fintype Ω] {μ : Ω → ℚ} {Z : Ω → Finset (Fin n)}
    {δ : ℝ} (s : Stage) (u : Point (Fin n))
    (h : Layer (List.finRange n) δ μ Z)
    (hb : (1:ℝ)/2^k ≤ (s.a:ℝ)/2) (hδ : δ ≤ 1)
    (hc : 1-(s.ζ:ℝ) ≤ (1-δ)^k * (1-(1/2^k)/((s.a:ℝ)/2))^2)

include h in
theorem shared_upper (k : ℕ) {x : Fin n → ℝ} (hx : s.nodeAllowed u x)
    (f : Finset (Fin n) → ℝ) (hf : Submodular f) :
    (∑ w, (sharedMass s.levelDen k μ w:ℝ)*f (sharedSet k Z x w)) ≤
      draw (List.finRange n) x f := by
  have hl : Full (List.finRange n) := ⟨List.nodup_finRange _,fun i => List.mem_finRange i⟩
  exact DetRound.independent_upper hl hf (shared_assoc h.nn h.assoc s.levelDen_pos k x)
    (by exact_mod_cast sharedMass_total h.total s.levelDen_pos k)
    (s.nodeAllowed_prob u hx) (h.shared_mean s.levelDen_pos k (s.nodeLevels_discrete u hx))

def fairCoupled (h : Layer (List.finRange n) δ μ Z)
    (hb : (1:ℝ)/2^k ≤ (s.a:ℝ)/2) (hδ : δ ≤ 1)
    (hc : 1-(s.ζ:ℝ) ≤ (1-δ)^k * (1-(1/2^k)/((s.a:ℝ)/2))^2) :
    s.Coupled u (Fin s.levelDen × (Fin k → Ω)) where
  w := sharedMass s.levelDen k μ
  Y := sharedSet k Z
  nonneg := sharedMass_nn h.nn k
  total := sharedMass_total h.total s.levelDen_pos k
  nested := shared_nested k Z (s.nodeAllowed u)
  mean := fun _ hx => h.shared_mean s.levelDen_pos k (s.nodeLevels_discrete u hx)
  approx := fun _ hx f hf hn =>
    ⟨s.shared_lower u h hb hδ hc hx f hf hn,s.shared_upper u h k hx f hf⟩

theorem fairCoupled_assoc (X : s.g.Diag) :
    s.DenseAssociated u X (s.fairCoupled u h hb hδ hc) :=
  shared_assoc h.nn h.assoc s.levelDen_pos k (s.nodeRate u ∅ X.val)

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.fairCoupled
#print axioms Tight.FiniteLP.Stage.fairCoupled_assoc
