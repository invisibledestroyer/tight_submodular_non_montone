import DetRoundWalk
import StagePacked

/-! Exact finite-law endpoint evaluation and deterministic rounding.
Only marked, strictly fractional coordinates cause branching. -/
namespace Tight.DetRound
open Finset Sampling Compare Packing
variable {I Ω R : Type} [DecidableEq I] [Fintype Ω]

def enumerate [Field R] (q : I → ℚ) : List I → (Finset I → R) → R
  | [], f => f ∅
  | i :: l, f =>
    if q i = 0 then enumerate q l f
    else if q i = 1 then enumerate q l (fun A => f (insert i A))
    else (1-(q i:R))*enumerate q l f +
      (q i:R)*enumerate q l (fun A => f (insert i A))

def patchQ (A S : Finset I) (L : Mixture I) (i : I) : ℚ :=
  if i ∈ S then coord L i else if i ∈ A then 1 else 0

def evaluate [Field R] (p : Ω → ℚ) (Z : Ω → Finset I) (l : List I)
    (f : Finset I → R) (S : Finset I) (L : Mixture I) : R :=
  ∑ o, (p o:R) * enumerate (patchQ (Z o) S L) l f

def compare [Field R] (le : R → R → Bool) (p : Ω → ℚ) (Z : Ω → Finset I) (l : List I)
    (f : Finset I → R) : Comparator I :=
  fun S L K => le (evaluate p Z l f S L) (evaluate p Z l f S K)

lemma enumerate_eq (q : I → ℚ) (l : List I) (f : Finset I → ℝ) :
    enumerate q l f = draw l (fun i => (q i:ℝ)) f := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    have he : draw (i :: l) (fun j => (q j:ℝ)) f =
        (1-(q i:ℝ))*draw l (fun j => (q j:ℝ)) f +
          (q i:ℝ)*draw l (fun j => (q j:ℝ)) (fun A => f (insert i A)) := by
      rw [draw]
      exact draw_linear (f := f) (g := fun A => f (insert i A)) _ _
    rw [enumerate,he,ih,ih]
    split
    · rename_i h
      simp [h]
    split
    · rename_i h
      simp [h]
    exact rfl

lemma evaluate_eq (p : Ω → ℚ) (Z : Ω → Finset I) (l : List I) (f : Finset I → ℝ)
    (S : Finset I) (L : Mixture I) :
    evaluate p Z l f S L = score (fun o => (p o:ℝ)) Z l f S (vector L) := by
  refine sum_congr rfl fun o _ => ?_
  have h : (fun i => (patchQ (Z o) S L i:ℝ)) = splice (vertex (Z o)) (vector L) S := by
    ext i
    simp [patchQ,vertex,splice,vector,apply_ite Rat.cast]
  rw [enumerate_eq,h]

lemma exact_comparison {le : ℝ → ℝ → Bool} (hle : ∀ x y, le x y = true ↔ x ≤ y)
    (p : Ω → ℚ) (Z : Ω → Finset I) (l : List I) (f : Finset I → ℝ) :
    Exact (compare le p Z l f) (fun o => (p o:ℝ)) Z l f := by
  intro S L K
  rw [compare,hle,evaluate_eq,evaluate_eq]

def round [Field R] (test : Finset I → Bool) (le : R → R → Bool)
    (p : Ω → ℚ) (Z : Ω → Finset I) (l : List I) (f : Finset I → R)
    (L : Mixture I) (y : I → ℚ) : Finset I :=
  algorithm test (compare le p Z l f) l (refineMix y l L)

variable [Fintype I] {P : Finset I → Prop} {test : Finset I → Bool}
  {le : ℝ → ℝ → Bool} {p : Ω → ℚ} {Z : Ω → Finset I}
  {l : List I} {f : Finset I → ℝ} {L : Mixture I}

def margQ (p : Ω → ℚ) (Z : Ω → Finset I) (i : I) : ℚ :=
  ∑ o, if i ∈ Z o then p o else 0

lemma marg_cast (p : Ω → ℚ) (Z : Ω → Finset I) (i : I) :
    (margQ p Z i:ℝ) = marginal (fun o => (p o:ℝ)) Z i := by
  simp [margQ,marginal,apply_ite Rat.cast]

/-- Exact deterministic guarantee under domination of the rational marginals
by a convex decomposition. The numerical comparison uses the supplied oracle. -/
theorem round_spec (M : Independent P) (ht : ∀ U, test U = true ↔ P U)
    (hle : ∀ x y, le x y = true ↔ x ≤ y) (hl : Full l) (hf : Submodular f)
    (hn : ∀ o, 0 ≤ p o) (hu : ∑ o, p o = 1)
    (hc : Associated (fun o => (p o:ℝ)) Z)
    (hL : Valid P L) (hs : total L = 1) (hm : ∀ i, margQ p Z i ≤ coord L i) :
    let U := round test le p Z l f L (margQ p Z)
    P U ∧ (∑ o, (p o:ℝ)*f (Z o)) ≤ f U := by
  have hy (i : I) : 0 ≤ margQ p Z i ∧ margQ p Z i ≤ coord L i := by
    refine ⟨sum_nonneg ?_,hm i⟩
    intro o _
    split
    · exact hn o
    exact le_rfl
  have hμ (o) : 0 ≤ (p o:ℝ) := by exact_mod_cast hn o
  have hu' : ∑ o, (p o:ℝ) = 1 := by exact_mod_cast hu
  obtain ⟨hv,htot,_,he⟩ := refine_spec M l hL hy
  apply algorithm_spec M ht hl hf hμ hc (exact_comparison hle p Z l f) hu' hv (htot.trans hs)
  intro i
  rw [vector,he,if_pos (hl.2 i),marg_cast]

end Tight.DetRound

namespace Tight.FiniteLP.Stage
open Tight.DetRound Tight.Sampling Tight.Compare Tight.Packing
variable {I Ω R : Type} [DecidableEq I] [Fintype I] [Encodable I] [Fintype Ω]
    (s : Stage) (u : Point I)

def detRound [Field R] (test : Finset I → Bool) (le : R → R → Bool) (W : Finset I)
    (p : Ω → ℚ) (Z : Ω → Finset I) (l : List I) (f : Finset I → R) : Finset I :=
  DetRound.round test le p Z l f (s.packedMixture u test W) (margQ p Z)

theorem detRound_spec {P : Finset I → Prop} {test : Finset I → Bool}
    {le : ℝ → ℝ → Bool} {p : Ω → ℚ} {Z : Ω → Finset I}
    {l : List I} {f : Finset I → ℝ} {W : Finset I}
    (M : Independent P) (ht : ∀ U, test U = true ↔ P U)
    (hw : s.res u P W) (hle : ∀ x y, le x y = true ↔ x ≤ y)
    (hl : Full l) (hf : Submodular f)
    (hn : ∀ o, 0 ≤ p o) (hu : ∑ o, p o = 1)
    (hc : Associated (fun o => (p o:ℝ)) Z)
    (hm : ∀ i, margQ p Z i ≤ s.packedRate u W i) :
    let U := s.detRound u test le W p Z l f
    P U ∧ (∑ o, (p o:ℝ)*f (Z o)) ≤ f U := by
  obtain ⟨hv,hs,_,he⟩ := s.packed_spec u M ht hw
  exact round_spec M ht hle hl hf hn hu hc hv hs (fun i => (hm i).trans_eq (he i).symm)

end Tight.FiniteLP.Stage
#print axioms Tight.DetRound.exact_comparison
#print axioms Tight.DetRound.round_spec
#print axioms Tight.FiniteLP.Stage.detRound_spec
