import FairBits

/-! One binary digit enforces intersection at low biases and union at
high biases. Freezing either input preserves submodularity. -/
namespace Tight.Fair
open Finset Sampling Compare
variable {I : Type} [DecidableEq I] [Fintype I] {l : List I}
    (x : I → ℝ) (A T : Finset I) {g : Finset I → ℝ}

lemma gate_comm : gate x A T = gate x T A := by
  ext i
  simp only [mem_gate]
  split <;> tauto

lemma gate_union (B : Finset I) :
    gate x (A ∪ B) T = gate x A T ∪ gate x B T := by
  ext i
  simp only [mem_gate,mem_union]
  split <;> tauto

lemma gate_inter (B : Finset I) :
    gate x (A ∩ B) T = gate x A T ∩ gate x B T := by
  ext i
  simp only [mem_gate,mem_inter]
  split <;> tauto

theorem gate_submod_left (hg : Submodular g) : Submodular (fun B => g (gate x B T)) := by
  intro U V
  dsimp only
  rw [gate_union,gate_inter]
  exact hg _ _

theorem gate_submod_right (hg : Submodular g) : Submodular (fun B => g (gate x A B)) := by
  simp_rw [gate_comm x A]
  exact gate_submod_left x A hg

lemma gate_both (i : I) : gate x (insert i A) (insert i T) = insert i (gate x A T) := by
  ext j
  by_cases hj : j = i
  · subst j
    simp
  simp [hj]

lemma gate_one {i : I} (hi : i ∉ T) :
    gate x (insert i A) T =
      if x i ≤ 1/2 then gate x A T else insert i (gate x A T) := by
  ext j
  by_cases hj : j = i
  · subst j
    by_cases hh : x i ≤ 1/2 <;> simp [hh,hi,-one_div]
  split <;> simp [hj]

private lemma gate_trial (y : I → ℝ) (g : Finset I → ℝ) {i : I} (ha : i ∉ A) (ht : i ∉ T) :
    (1-1/2)*trial (y i) i (fun B => g (gate x A B)) T +
      (1/2)*trial (y i) i (fun B => g (gate x (insert i A) B)) T =
      trial (if x i ≤ 1/2 then y i/2 else (1+y i)/2) i g (gate x A T) := by
  simp only [trial]
  rw [gate_both,gate_one x A T ht,gate_comm x A (insert i T),gate_one x T A ha,gate_comm x T A]
  split <;> ring

theorem gate_draw_nodup (hl : l.Nodup) (y : I → ℝ) (g : Finset I → ℝ) :
    draw l (fun _ => 1/2) (fun A => draw l y (fun T => g (gate x A T))) =
      draw l (fun i => if x i ≤ 1/2 then y i/2 else (1+y i)/2) g := by
  induction l generalizing g with
  | nil =>
    have he : gate x ∅ ∅ = ∅ := by ext i; simp
    simp [draw,he]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    simp only [draw]
    rw [← ih hl]
    apply draw_excludes hi
    intro A ha
    rw [trial,← draw_linear]
    apply draw_excludes hi
    exact fun T ht => gate_trial x A T y g ha ht

theorem gate_draw (hl : Full l) (x y : I → ℝ) (g : Finset I → ℝ) :
    draw l (fun _ => 1/2) (fun A => draw l y (fun T => g (gate x A T))) =
      draw l (fun i => if x i ≤ 1/2 then y i/2 else (1+y i)/2) g :=
  gate_draw_nodup x hl.1 y g

end Tight.Fair
#print axioms Tight.Fair.gate_draw
#print axioms Tight.Fair.gate_submod_left
#print axioms Tight.Fair.gate_submod_right
