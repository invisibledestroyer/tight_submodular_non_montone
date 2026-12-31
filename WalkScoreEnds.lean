import WalkScore

/-! Initial and final identities for the partially detached law. -/
namespace Tight.GridRound
open Finset Sampling Compare
variable {I Ω : Type} [DecidableEq I] [Fintype Ω]
    {μ : Ω → ℝ} {p : Ω → ℚ} {Z : Ω → Finset I} {l : List I} {f : Finset I → ℝ}
    {Q : ℕ} {S : Finset (Option I)} {z : Option I → ℕ}

lemma untouched_start [Fintype I] (he : ∀ x, DetRound.margQ p Z x = rate Q z x) :
    Untouched (fun o => (p o:ℝ)) Z Q ∅ z := by
  intro x _
  rw [← DetRound.marg_cast,he]
  rfl

lemma integral_rate {n : ℕ} (h : n ≤ Q) (hd : Q ∣ n) : n = 0 ∨ n = Q := by
  rcases Nat.eq_zero_or_pos n with h₀|hp
  · exact Or.inl h₀
  exact Or.inr (le_antisymm h (Nat.le_of_dvd hp hd))

private lemma support_fixed (hμ : ∀ o, 0 ≤ μ o) (hu : ∑ o, μ o = 1)
    {o : Ω} (ho : μ o ≠ 0) (x : I) {A : Finset I}
    (he : marginal μ Z x = vertex A x) :
    x ∈ Z o ↔ x ∈ A := by
  have hp := lt_of_le_of_ne (hμ o) (Ne.symm ho)
  by_cases hx : x ∈ A
  · rw [vertex,if_pos hx] at he
    refine iff_of_true ?_ hx
    by_contra hno
    have hs := single_le_sum (s := univ) (f := fun w => μ w -
        (if x ∈ Z w then μ w else 0)) (fun w _ => sub_nonneg.mpr (by
          split
          · exact le_rfl
          exact hμ w)) (mem_univ o)
    dsimp only at hs
    rw [if_neg hno,sub_zero,sum_sub_distrib,hu,← marginal,he,sub_self] at hs
    exact hp.not_ge hs
  rw [vertex,if_neg hx] at he
  refine iff_of_false ?_ hx
  intro hyes
  have hs := single_le_sum (s := univ) (f := fun w => if x ∈ Z w then μ w else 0)
    (fun w _ => by dsimp only; split; exact hμ w; exact le_rfl) (mem_univ o)
  dsimp only at hs
  rw [if_pos hyes,← marginal,he] at hs
  exact hp.not_ge hs

theorem score_finish [Fintype I] (hl : Full l) (hμ : ∀ o, 0 ≤ μ o)
    (hu : ∑ o, μ o = 1) (hm : Untouched μ Z Q S z)
    (hQ : 0 < Q) (hz : ∀ x : I, z (some x) ≤ Q)
    (hi : ∀ x : I, Q ∣ z (some x)) :
    score μ Z l f Q S z = f (univ.filter fun x => z (some x) = Q) := by
  let A : Finset I := univ.filter fun x => z (some x) = Q
  have he : realVec Q z = vertex A := by
    funext x
    rcases integral_rate (hz x) (hi x) with h|h
    · simp [realVec_eq,vertex,A,h,hQ.ne]
    simp [realVec_eq,vertex,A,h,hQ.ne']
  have ha : A ⊆ l.toFinset := fun x _ => List.mem_toFinset.mpr (hl.2 x)
  rw [Untouched,he] at hm
  rw [score,he,DetRound.score]
  change _ = f A
  calc
    _ = ∑ o, μ o * f A := by
      apply sum_congr rfl
      intro o _
      by_cases ho : μ o = 0
      · simp [ho]
      have hv : splice (vertex (Z o)) (vertex A) (marks S) = vertex A := by
        funext x
        by_cases hx : x ∈ marks S
        · simp [splice,hx]
        simp only [splice,if_neg hx,vertex,support_fixed hμ hu ho x (hm x hx)]
      rw [hv,at_vertex,inter_eq_right.mpr ha]
    _ = _ := by rw [← sum_mul,hu,one_mul]

end Tight.GridRound
#print axioms Tight.GridRound.untouched_start
#print axioms Tight.GridRound.score_finish
