import DetRoundCost

/-! Probabilities of the genuine coordinates in the integral grid walk.
The additional slack coordinate is invisible to both the law and f. -/
namespace Tight.GridRound
open Finset Sampling Compare
variable {I Ω : Type} [DecidableEq I] [Fintype Ω]

def rate (Q : ℕ) (z : Option I → ℕ) (x : I) : ℚ := (z (some x) : ℚ) / Q

noncomputable def realVec (Q : ℕ) (z : Option I → ℕ) (x : I) : ℝ := rate Q z x

def marks (S : Finset (Option I)) : Finset I :=
  S.biUnion fun x => match x with | none => ∅ | some i => {i}

@[simp] lemma mem_marks {S : Finset (Option I)} {i : I} : i ∈ marks S ↔ some i ∈ S := by
  constructor
  · intro hi
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hi
    cases x with
    | none => contradiction
    | some j =>
      have he : i = j := mem_singleton.mp h
      exact he.symm ▸ hx
  intro h
  exact mem_biUnion.mpr ⟨some i,h,mem_singleton_self _⟩

@[simp] lemma marks_empty : marks (∅ : Finset (Option I)) = ∅ := by ext; simp

noncomputable abbrev score (μ : Ω → ℝ) (Z : Ω → Finset I) (l : List I)
    (f : Finset I → ℝ) (Q : ℕ) (S : Finset (Option I)) (z : Option I → ℕ) :=
  DetRound.score μ Z l f (marks S) (realVec Q z)

abbrev Untouched (μ : Ω → ℝ) (Z : Ω → Finset I) (Q : ℕ)
    (S : Finset (Option I)) (z : Option I → ℕ) :=
  DetRound.Untouched μ Z (marks S) (realVec Q z)

variable {μ : Ω → ℝ} {Z : Ω → Finset I} {l : List I} {f : Finset I → ℝ}
    {Q : ℕ} {S : Finset (Option I)} {z : Option I → ℕ}

omit [DecidableEq I] in
lemma realVec_eq (Q : ℕ) (z : Option I → ℕ) (x : I) :
    realVec Q z x = (z (some x) : ℝ) / Q := by simp [realVec,rate]

lemma realVec_prob (hQ : 0 < Q) (hz : ∀ x : I, z (some x) ≤ Q) :
    ProbVec (realVec Q z) := by
  intro i
  rw [realVec_eq]
  exact ⟨by positivity,(div_le_one (by exact_mod_cast hQ)).mpr (by exact_mod_cast hz i)⟩

lemma score_start (hl : Full l) :
    score μ Z l f Q ∅ z = ∑ o, μ o * f (Z o) := by
  rw [score,marks_empty,DetRound.score_empty hl]

/-- Detaching all remaining constant bits certifies the final integral answer. -/
theorem score_end [Fintype I] (hl : Full l) (hf : Submodular f)
    (hc : DetRound.Associated μ Z) (hu : ∑ o, μ o = 1)
    (hm : Untouched μ Z Q S z) (hQ : 0 < Q)
    (hi : ∀ x : I, z (some x) = 0 ∨ z (some x) = Q) :
    score μ Z l f Q S z ≤ f (univ.filter fun x => z (some x) = Q) := by
  let A : Finset I := univ.filter fun x => z (some x) = Q
  have he : realVec Q z = vertex A := by
    funext x
    rcases hi x with h|h
    · simp [realVec_eq,vertex,A,h,hQ.ne]
    simp [realVec_eq,vertex,A,h,hQ.ne']
  have ha : A ⊆ l.toFinset := fun x _ => List.mem_toFinset.mpr (hl.2 x)
  rw [Untouched,he] at hm
  rw [score,he]
  refine (DetRound.detach hl hf hc (DetRound.vertex_prob A) hm (subset_univ _)).trans_eq ?_
  rw [DetRound.score_full hu,at_vertex,inter_eq_right.mpr ha]

end Tight.GridRound
#print axioms Tight.GridRound.score_end
