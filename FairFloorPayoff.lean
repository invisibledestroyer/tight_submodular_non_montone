import FairFloorGrid
import FairChord

/-! The complement pairing gives exact half marginals. Rounding loses
at most four fair expectations per unit mass discarded. -/
namespace Tight.Fair
open Finset Sampling Compare
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
    {q : Ω → ℚ} {p : Ω → ℝ} {Z : Ω → Finset I} {l : List I} {δ β : ℝ}

theorem robust_half (e : Ω ≃ Ω) (he : ∀ o, q (e o) = q o)
    (hz : ∀ o, Z (e o) = (Z o)ᶜ) (i : I) :
    marginal (fun w => (robustMass q w:ℝ)) (robustSet Z) i = 1/2 := by
  have hs : (∑ o, (q o:ℝ) * vertex (Z o) i) =
      ∑ o, ((q o:ℝ) - (q o:ℝ) * vertex (Z o) i) := by
    rw [← e.sum_comp (fun o => (q o:ℝ)*vertex (Z o) i)]
    apply sum_congr rfl
    intro o _
    by_cases hi : i ∈ Z o <;> simp [he,hz,vertex,hi]
  rw [sum_sub_distrib] at hs
  have h : (∑ w, (robustMass q w:ℝ)*vertex (robustSet Z w) i) = 1/2 := by
    rw [robust_sum q Z (fun U => vertex U i)]
    have h₀ : vertex (∅ : Finset I) i = 0 := by simp [vertex]
    have h₁ : vertex univ i = 1 := by simp [vertex]
    rw [h₀,h₁]
    linarith only [hs]
  simpa only [marginal,vertex,mul_ite,mul_one,mul_zero] using h

lemma robust_subprob (ht : ∑ o, p o = 1) (hb : 0 ≤ β)
    (hu : ∀ o, (q o:ℝ) ≤ (1-β)*p o) : (∑ o, (q o:ℝ)) ≤ 1 := by
  have h := sum_le_sum (s := univ) fun o _ => hu o
  rw [← mul_sum,ht,mul_one] at h
  exact h.trans (sub_le_self _ hb)

theorem robust_loss (hl : Full l) (hu : ∀ o, (q o:ℝ) ≤ (1-β)*p o)
    (he : (∑ o, ((1-β)*p o - (q o:ℝ))) ≤ β^2/16)
    {f : Finset I → ℝ} (hf : Submodular f) (hn : ∀ U, 0 ≤ f U) (Z : Ω → Finset I) :
    (1-β)*(∑ o, p o * f (Z o)) - (∑ o, (q o:ℝ) * f (Z o)) ≤
      β^2/16 * (4 * draw l (fun _ => 1/2) f) := by
  have h := sum_le_sum (s := univ) fun o _ =>
    mul_le_mul_of_nonneg_left (point_le_four hl hf hn (Z o)) (sub_nonneg.mpr (hu o))
  rw [← sum_mul] at h
  have hc := mul_le_mul_of_nonneg_right he (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (draw_nonneg (l := l) hn half_prob))
  refine le_trans (le_of_eq ?_) (h.trans hc)
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro o _
  ring

theorem robust_lower (hl : Full l) (hd : 0 < δ) (hd' : δ < 1) (ht : ∑ o, p o = 1)
    (hu : ∀ o, (q o:ℝ) ≤ (1-δ/4)*p o)
    (he : (∑ o, ((1-δ/4)*p o - (q o:ℝ))) ≤ (δ/4)^2/16)
    {f : Finset I → ℝ} (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hlow : (1-δ/2)*draw l (fun _ => 1/2) f ≤ ∑ o, p o * f (Z o)) :
    (1-δ)*draw l (fun _ => 1/2) f ≤ ∑ w, (robustMass q w:ℝ)*f (robustSet Z w) := by
  rw [robust_sum]
  have hp := robust_subprob ht (β := δ/4) (by positivity) hu
  refine le_trans ?_ (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hp) (by norm_num)) (add_nonneg (hn _) (hn _))))
  have h := robust_loss hl hu he hf hn Z
  have h₀ := draw_nonneg (l := l) hn half_prob
  have hc := mul_le_mul_of_nonneg_left hlow (show (0:ℝ) ≤ 1-δ/4 by linarith only [hd'])
  linarith only [h,hc,mul_nonneg hd.le h₀,mul_nonneg (sq_nonneg δ) h₀]

end Tight.Fair
#print axioms Tight.Fair.robust_half
#print axioms Tight.Fair.robust_lower
