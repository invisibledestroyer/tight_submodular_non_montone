import WalkBase
import WalkScore

/-! A transfer in either direction on the grid is an affine change of one
coordinate (slack) or an exchange of two ordinary coordinates. -/
namespace Tight.GridRound
open Finset Sampling Compare Packing
variable {I Ω : Type} [DecidableEq I] [Fintype Ω]
    {μ : Ω → ℝ} {Z : Ω → Finset I} {l : List I} {f : Finset I → ℝ}
    {Q a b : ℕ} {S : Finset (Option I)} {z : Option I → ℕ} {i j : Option I}

lemma exchange_units (h : i ≠ j) :
    Change (marks {j}) (marks {i}) (marks {i}) (marks {j}) := by
  cases i <;> cases j
  · contradiction
  · rename_i y
    simpa [marks] using (Change.drop (A := {y}) (B := ∅) y (by simp) (by simp))
  · rename_i x
    simpa [marks] using (Change.gain (A := ∅) (B := {x}) x (by simp) (by simp))
  rename_i x y
  have hn : x ≠ y := by simpa using h
  simpa [marks] using (Change.swap (A := {y}) (B := {x}) y x
    (by simp) (by simp [Ne.symm hn]) (by simp [hn]) (by simp))

lemma units_mark (h : i ≠ j) (S : Finset (Option I)) :
    DetRound.mark (marks S) (marks {j}) (marks {i}) (marks {i}) (marks {j}) =
      marks (insert i (insert j S)) := by
  ext x
  simp only [DetRound.mark,mem_union,mem_diff,mem_marks,mem_singleton,mem_insert]
  have hh : ¬ (some x = i ∧ some x = j) := fun hh => h (hh.1.symm.trans hh.2)
  tauto

lemma rate_move (Q : ℕ) (i : Option I) (ha : a ≤ z j) (x : I) :
    realVec Q (move z i j a) x = realVec Q z x +
      ((a:ℝ)/Q)*vertex (marks {i}) x - ((a:ℝ)/Q)*vertex (marks {j}) x := by
  have hm := mass_move (i := i) ha {some x}
  simp only [sum_singleton,mem_singleton] at hm
  have he : (move z i j a (some x) : ℝ) + (if some x = j then (a:ℝ) else 0) =
      (z (some x) : ℝ) + (if some x = i then (a:ℝ) else 0) := by
    by_cases hi : some x = i <;> by_cases hj : some x = j <;>
      simp only [eq_comm (a := i) (b := some x),eq_comm (a := j) (b := some x)] at hm <;>
      simp only [hi,hj,↓reduceIte] at hm ⊢ <;> exact_mod_cast hm
  rw [realVec_eq,realVec_eq,eq_sub_iff_add_eq.mpr he]
  simp only [vertex,mem_marks,mem_singleton,sub_div,add_div,mul_ite,mul_one,mul_zero,
    ite_div,zero_div]

theorem move_endpoint (hl : Full l) (hf : Submodular f) (hμ : ∀ w, 0 ≤ μ w)
    (hc : DetRound.Associated μ Z) (hm : Untouched μ Z Q S z)
    (hQ : 0 < Q) (hz : ∀ x : I, z (some x) ≤ Q)
    (hij : i ≠ j) (ha : 0 < a) (hb : 0 < b) (haj : a ≤ z j) (hbi : b ≤ z i) :
    let T := insert i (insert j S)
    score μ Z l f Q S z ≤ max (score μ Z l f Q T (move z i j a))
      (score μ Z l f Q T (move z j i b)) ∧
    Untouched μ Z Q T (move z i j a) ∧ Untouched μ Z Q T (move z j i b) := by
  let α := (a:ℝ)/Q
  let β := (b:ℝ)/Q
  let w := fun x => realVec Q z x - α * vertex (marks {j}) x - β * vertex (marks {i}) x
  have h0 : realVec Q z = pair w α β (marks {j}) (marks {i}) := by
    ext x
    unfold pair w
    ring
  have h1 : realVec Q (move z i j a) = pair w α β (marks {i}) (marks {i}) := by
    ext x
    rw [rate_move Q i haj]
    unfold pair w α β
    ring
  have h2 : realVec Q (move z j i b) = pair w α β (marks {j}) (marks {j}) := by
    ext x
    rw [rate_move Q j hbi]
    unfold pair w α β
    ring
  have hprob := realVec_prob hQ hz
  rw [h0] at hprob
  rw [Untouched,h0] at hm
  dsimp only [score,Untouched]
  rw [h0,h1,h2,← units_mark hij]
  exact ⟨DetRound.endpoint hl hf hμ hc (exchange_units hij)
    (by unfold α; positivity) (by unfold β; positivity) hprob hm,
    DetRound.untouched_move hm⟩

end Tight.GridRound
#print axioms Tight.GridRound.move_endpoint
