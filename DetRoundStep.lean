import DetRoundDetach
import PackRound

/-! After detaching the moving bits, compare the two globally feasible
exchange endpoints of the current convex decomposition. -/
noncomputable section
namespace Tight.DetRound
open Finset Sampling Compare Packing
variable {Ω I : Type} [Fintype Ω] [DecidableEq I] {μ : Ω → ℝ} {Z : Ω → Finset I}
    {l : List I} {f : Finset I → ℝ} {S A B C D : Finset I} {a b : ℝ} {w : I → ℝ}

def mark (S A B C D : Finset I) := S ∪ (diff A C ∪ diff B D)

lemma stable {i : I} (hi : i ∉ mark S A B C D) :
    (i ∈ A ↔ i ∈ C) ∧ (i ∈ B ↔ i ∈ D) := by
  simpa only [mem_union,not_or,mem_diff,not_not] using (not_or.mp (mt mem_union.mpr hi)).2

lemma untouched_move (hm : Untouched μ Z S (pair w a b A B)) :
    Untouched μ Z (mark S A B C D) (pair w a b C B) ∧
      Untouched μ Z (mark S A B C D) (pair w a b A D) := by
  constructor <;> intro i hi
  all_goals
    rw [hm i (fun h => hi (mem_union_left _ h))]
    simp only [pair,vertex,(stable hi).1,(stable hi).2]

private def base (w : I → ℝ) (a b : ℝ) (S A B U : Finset I) (i : I) : ℝ :=
  if i ∈ S then w i else vertex U i - a * vertex A i - b * vertex B i

private lemma patch (w : I → ℝ) (a b : ℝ) (S A B C D U : Finset I)
    (he : ∀ i, i ∉ S → (i ∈ A ↔ i ∈ C) ∧ (i ∈ B ↔ i ∈ D)) :
    splice (vertex U) (pair w a b C D) S = pair (base w a b S A B U) a b C D := by
  funext i
  by_cases hi : i ∈ S
  · simp [splice,pair,base,hi]
  simp only [pair,splice,base,if_neg hi,vertex,(he i hi).1,(he i hi).2]
  ring

lemma score_chord (hl : Full l) (hf : Submodular f)
    (hμ : ∀ w, 0 ≤ μ w) (Z : Ω → Finset I) (hz : ProbVec (pair w a b A B))
    (ha : 0 < a) (hb : 0 < b) (h : Change A B C D)
    (hs : ∀ i, i ∉ S → (i ∈ A ↔ i ∈ C) ∧ (i ∈ B ↔ i ∈ D)) :
    score μ Z l f S (pair w a b A B) ≤
      b/(a+b)*score μ Z l f S (pair w a b C B) +
      a/(a+b)*score μ Z l f S (pair w a b A D) := by
  simp only [score,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro o _
  have hx := splice_prob (vertex_prob (Z o)) hz S
  have h₀ := patch w a b S A B A B (Z o) (fun _ _ => ⟨Iff.rfl,Iff.rfl⟩)
  have h₁ := patch w a b S A B C B (Z o) (fun i hi => ⟨(hs i hi).1,Iff.rfl⟩)
  have h₂ := patch w a b S A B A D (Z o) (fun i hi => ⟨Iff.rfl,(hs i hi).2⟩)
  rw [h₀] at hx
  rw [h₀,h₁,h₂]
  linarith only [mul_le_mul_of_nonneg_left (h.value hl hf ha hb hx) (hμ o)]

/-- A global comparison of two candidate scores is enough for one update. -/
theorem endpoint (hl : Full l) (hf : Submodular f)
    (hμ : ∀ w, 0 ≤ μ w) (hc : Associated μ Z)
    (h : Change A B C D) (ha : 0 < a) (hb : 0 < b)
    (hz : ProbVec (pair w a b A B)) (hm : Untouched μ Z S (pair w a b A B)) :
    score μ Z l f S (pair w a b A B) ≤
      max (score μ Z l f (mark S A B C D) (pair w a b C B))
          (score μ Z l f (mark S A B C D) (pair w a b A D)) := by
  let T := mark S A B C D
  have hs : S ⊆ T := subset_union_left
  refine (detach hl hf hc hz hm hs).trans ((score_chord hl hf hμ Z hz ha hb h
    (S := T) (fun _ hi => stable hi)).trans ?_)
  let X := score μ Z l f T (pair w a b C B)
  let Y := score μ Z l f T (pair w a b A D)
  have hp := add_pos ha hb
  have hx := mul_le_mul_of_nonneg_left (le_max_left X Y) (div_nonneg hb.le hp.le)
  have hy := mul_le_mul_of_nonneg_left (le_max_right X Y) (div_nonneg ha.le hp.le)
  exact (add_le_add hx hy).trans_eq (by rw [← add_mul,← add_div,add_comm b a,div_self hp.ne',one_mul])

end Tight.DetRound
#print axioms Tight.DetRound.score_chord
#print axioms Tight.DetRound.endpoint
