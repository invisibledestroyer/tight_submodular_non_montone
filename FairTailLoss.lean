import FairChord

/-! A finite Markov estimate in a form that also covers zero-dimensional
input. Compare a test before and after changing the large-norm outcomes. -/
noncomputable section
namespace Tight.Fair
open Finset Sampling Compare
variable {I Ω J : Type} [DecidableEq I] [Fintype I] [Fintype Ω] [Fintype J]
    {l : List I} {δ θ : ℝ} {p : Ω → ℝ} {Y Z : Ω → Finset I}
    {g : Ω → ℕ} {L : ℕ} {f : Finset I → ℝ}

theorem tail_loss (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hp : ∀ w, 0 ≤ p w) (ht : 0 ≤ θ)
    (hm : ∑ w, p w * (g w:ℝ) ≤ θ * L)
    (he : ∀ w, g w ≤ L → Z w = Y w)
    (hy : (1-δ)*draw l (fun _ => 1/2) f ≤ ∑ w, p w*f (Y w)) :
    (1-(δ+4*θ))*draw l (fun _ => 1/2) f ≤ ∑ w, p w*f (Z w) := by
  classical
  let b (w : Ω) : ℝ := if g w ≤ L then 0 else 1
  have hb : ∑ w, p w * b w ≤ θ := by
    apply le_of_mul_le_mul_right _ (show 0 < (L:ℝ)+1 by positivity)
    rw [sum_mul]
    refine le_trans ?_ (hm.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht))
    refine sum_le_sum fun w _ => ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hp w)
    by_cases hw : g w ≤ L
    · simp [b,hw]
    simp only [b,if_neg hw,one_mul]
    exact_mod_cast (show L+1 ≤ g w by omega)
  let U := draw l (fun _ => 1/2) f
  have hu : 0 ≤ 4*U := mul_nonneg (by norm_num) (draw_nonneg hn half_prob)
  have hw (w : Ω) : p w*f (Y w) ≤ p w*f (Z w) + p w*b w*(4*U) := by
    by_cases h : g w ≤ L
    · simp [b,h,he w h]
    simp only [b,if_neg h,mul_one]
    exact (mul_le_mul_of_nonneg_left (point_le_four hl hf hn _) (hp w)).trans
      (le_add_of_nonneg_left (mul_nonneg (hp w) (hn _)))
  have hh := hy.trans (sum_le_sum (s := univ) fun w _ => hw w)
  rw [sum_add_distrib,← sum_mul] at hh
  change (1-δ)*U ≤ _ at hh
  change (1-(δ+4*θ))*U ≤ _
  linarith only [hh,mul_le_mul_of_nonneg_right hb hu]

theorem norm_moment (v : Ω → J → ℤ) (L : ℕ)
    (hm : ∀ j, ∑ w, p w * ((v w j).natAbs:ℝ) ≤ θ * L) :
    ∑ w, p w * ((∑ j, (v w j).natAbs:ℕ):ℝ) ≤ θ * ((L * Fintype.card J:ℕ):ℝ) := by
  simp only [Nat.cast_sum,mul_sum]
  rw [sum_comm]
  apply le_trans (sum_le_sum (s := univ) fun j _ => hm j)
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

end Tight.Fair
#print axioms Tight.Fair.tail_loss
#print axioms Tight.Fair.norm_moment
