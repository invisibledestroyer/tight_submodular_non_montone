import DetRoundLaw

/-! Value of a partially detached law. Bits in S are resampled independently,
and all other bits are taken from the original outcome. -/
noncomputable section
namespace Tight.DetRound
open Finset Sampling Compare
variable {Ω I : Type} [Fintype Ω] [DecidableEq I] {μ : Ω → ℝ} {Z : Ω → Finset I}
  {l : List I} {f : Finset I → ℝ} {z : I → ℝ} {S T : Finset I}

def score (μ : Ω → ℝ) (Z : Ω → Finset I) (l : List I) (f : Finset I → ℝ)
    (S : Finset I) (z : I → ℝ) : ℝ :=
  ∑ w, μ w * draw l (splice (vertex (Z w)) z S) f

def Untouched (μ : Ω → ℝ) (Z : Ω → Finset I) (S : Finset I) (z : I → ℝ) : Prop :=
  ∀ i, i ∉ S → marginal μ Z i = z i

lemma vertex_prob (U : Finset I) : ProbVec (vertex U) := by
  intro i
  unfold vertex
  split <;> simp

lemma vertex_mono {A B : Finset I} (h : A ≤ B) : vertex A ≤ vertex B := by
  intro i
  by_cases hi : i ∈ A
  · simp [vertex,hi,show i ∈ B from h hi]
  simp only [vertex,if_neg hi]
  split <;> simp

lemma score_empty (hl : Full l) :
    score μ Z l f ∅ z = ∑ w, μ w * f (Z w) := by
  apply sum_congr rfl
  intro w _
  have e : splice (vertex (Z w)) z ∅ = vertex (Z w) := by ext i; simp [splice]
  have hs : Z w ⊆ l.toFinset := fun i _ => List.mem_toFinset.mpr (hl.2 i)
  rw [e,at_vertex,inter_eq_right.mpr hs]

lemma score_full [Fintype I] (hu : ∑ w, μ w = 1) :
    score μ Z l f univ z = draw l z f := by
  have e (U : Finset I) : splice (vertex U) z univ = z := by ext i; simp [splice]
  simp only [score,e,← sum_mul,hu,one_mul]

theorem detach_one (hl : Full l) (hf : Submodular f)
    (hc : Associated μ Z) (hz : ProbVec z) {i : I}
    (hy : marginal μ Z i = z i) (hi : i ∉ S) :
    score μ Z l f S z ≤ score μ Z l f (insert i S) z := by
  let A := fun U : Finset I => vertex U i
  let B := fun U => partialValue l f (splice (vertex U) z S) i
  have ha : Monotone A := fun _ _ h => vertex_mono h i
  have hb : Antitone B := fun U V h => partial_anti hl hf
    (splice_prob (vertex_prob U) hz S) (splice_prob (vertex_prob V) hz S)
    (splice_mono (vertex_mono h) le_rfl S) i
  have h := hc A B ha hb
  have he : (∑ w, μ w * A (Z w)) = z i := by
    simpa [A,vertex,mul_ite,marginal] using hy
  rw [he] at h
  apply sub_nonneg.mp
  have eq : score μ Z l f (insert i S) z - score μ Z l f S z =
      z i * (∑ w, μ w * B (Z w)) - ∑ w, μ w * (A (Z w) * B (Z w)) := by
    simp only [score,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro w _
    rw [← mul_sub,splice_delta hl f _ _ hi]
    unfold A B
    ring
  rw [eq]
  exact sub_nonneg.mpr h

theorem detach (hl : Full l) (hf : Submodular f) (hc : Associated μ Z)
    (hz : ProbVec z) (hm : Untouched μ Z S z) (hs : S ⊆ T) :
    score μ Z l f S z ≤ score μ Z l f T z := by
  suffices ∀ A, score μ Z l f S z ≤ score μ Z l f (S ∪ A) z from
    by simpa [union_eq_right.mpr hs] using this T
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [union_insert]
    by_cases hin : i ∈ S
    · rwa [insert_eq_of_mem (mem_union_left A hin)]
    exact ih.trans (detach_one hl hf hc hz (hm i hin) (by simp [hin,hi]))

theorem independent_upper [Fintype I] (hl : Full l) (hf : Submodular f)
    (hc : Associated μ Z) (hu : ∑ w, μ w = 1)
    (hz : ProbVec z) (he : ∀ i, marginal μ Z i = z i) :
    (∑ w, μ w * f (Z w)) ≤ draw l z f := by
  have h := detach hl hf hc hz (S := ∅) (fun i _ => he i) (empty_subset univ)
  rwa [score_empty hl,score_full hu] at h

end Tight.DetRound
#print axioms Tight.DetRound.detach_one
#print axioms Tight.DetRound.detach
#print axioms Tight.DetRound.independent_upper
