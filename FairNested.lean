import FairPrefix

/-! If one of the laws is supported on a chain of threshold sets, then
a bound on coordinate marginals controls the one-sided expectation loss
with no factor proportional to the number of coordinates. -/
namespace Tight.Fair
open Finset Compare
variable {I Ω Γ : Type} [DecidableEq I] [Fintype I] [Fintype Ω] [Fintype Γ]
    {μ : Ω → ℝ} {ν : Γ → ℝ}
    {Z : Ω → Finset I} {Y : Γ → Finset I}
    {f : Finset I → ℝ} {M ε : ℝ}

lemma affine_mean (hμ : ∑ w, μ w = 1) (Z : Ω → Finset I) (b : ℝ) (d : I → ℝ) :
    ∑ w, μ w * (b + ∑ i ∈ Z w, d i) = b + ∑ i, marginal μ Z i * d i := by
  have he (w : Ω) : ∑ i ∈ Z w, d i = ∑ i, if i ∈ Z w then d i else 0 := by
    rw [← sum_filter]
    simp
  simp only [he,mul_add,sum_add_distrib,← sum_mul,hμ,one_mul]
  congr 1
  simp only [marginal,mul_sum,sum_mul,ite_mul,mul_ite,mul_zero,zero_mul]
  exact sum_comm

theorem nested_loss (x : I → ℝ) (hf : Submodular f)
    (hn : ∀ S, 0 ≤ f S) (hb : ∀ S, f S ≤ M)
    (hμ : ∑ w, μ w = 1) (hν : ∑ w, ν w = 1) (hp : ∀ w, 0 ≤ ν w)
    (hz : ∀ w, ∃ t : ℝ, Z w = univ.filter (fun i => t ≤ x i))
    (he : 0 ≤ ε) (hm : ∀ i, |marginal μ Z i - marginal ν Y i| ≤ ε) :
    (∑ w, μ w*f (Z w)) - 2*M*ε ≤ ∑ w, ν w*f (Y w) := by
  obtain ⟨d,hlo,ht,hv⟩ := prefix_minorant x hf hn hb
  have hu (w : Ω) : f ∅ + ∑ i ∈ Z w, d i = f (Z w) := by
    obtain ⟨t,h⟩ := hz w
    rw [h,ht]
  have h₁ := affine_mean hμ Z (f ∅) d
  simp only [hu] at h₁
  have h₂ := sum_le_sum (s := univ) fun w _ => mul_le_mul_of_nonneg_left (hlo (Y w)) (hp w)
  rw [affine_mean hν Y] at h₂
  have hdiff : (∑ i, marginal μ Z i * d i) - ∑ i, marginal ν Y i * d i ≤ 2*M*ε := by
    rw [← sum_sub_distrib]
    apply le_trans _ (mul_le_mul_of_nonneg_right hv he)
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [← sub_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (hm i) (abs_nonneg _)
  linarith only [h₁,h₂,hdiff]

end Tight.Fair
#print axioms Tight.Fair.nested_loss
