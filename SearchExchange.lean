import Prefix

/-! The weighted exchange bound of §6.4. No independence between marginal
values and the exceptional event is used. -/
noncomputable section
namespace Tight.SearchBound
open Finset

variable {Ω : Type} [Fintype Ω]

def avg (μ v : Ω → ℝ) : ℝ := ∑ o, μ o * v o

lemma mono {μ v w : Ω → ℝ} (hm : ∀ o, 0 ≤ μ o) (h : ∀ o, v o ≤ w o) :
    avg μ v ≤ avg μ w :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hm i)

lemma nn {μ v : Ω → ℝ} (hm : ∀ o, 0 ≤ μ o) (h : ∀ o, 0 ≤ v o) :
    0 ≤ avg μ v := sum_nonneg fun i _ => mul_nonneg (hm i) (h i)

lemma av_sum {I : Type} (μ : Ω → ℝ) (a : Finset I) (v : Ω → I → ℝ) :
    (∑ i ∈ a, avg μ (fun o => v o i)) = avg μ (fun o => ∑ i ∈ a, v o i) := by
  simp only [avg,mul_sum]
  exact sum_comm

def bad (ν r t : ℝ) : ℝ := if ν*r < |t-r| then 1 else 0

lemma pointwise {ν r t m X Y b : ℝ} (hν : 0 ≤ ν) (hv : 2*ν ≤ 1)
    (hr : 0 ≤ r) (hrν : r ≤ ν) (ht : 0 ≤ t) (htu : t ≤ 1)
    (hb : 0 ≤ b) (hm : m ≤ b) (hx : -b ≤ X) (he : m - max (-Y) 0 ≤ X) :
    (1-ν)* (r*m) ≤ t*X + 2*ν * max (-m) 0 + 2*ν * max (-Y) 0 + 2*b * bad ν r t := by
  have hu : r ≤ 1 := by linarith
  have hm0 : 0 ≤ 2*ν * max (-m) 0 := mul_nonneg (by linarith) (le_max_right _ _)
  have hy0 : 0 ≤ 2*ν * max (-Y) 0 := mul_nonneg (by linarith) (le_max_right _ _)
  unfold bad
  split
  · have h1 : (1-ν)*(r*m) ≤ b := by
      apply le_trans (b := (1-ν)*(r*b))
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hr) (by linarith)
      exact (mul_le_of_le_one_left (mul_nonneg hr hb) (by linarith)).trans
        (mul_le_of_le_one_left hb hu)
    have h2 := mul_le_mul_of_nonneg_left hx ht
    linarith only [h1,h2,mul_le_mul_of_nonneg_right htu hb,hm0,hy0]
  · rename_i h
    obtain ⟨h1,h2⟩ := abs_le.mp (le_of_not_gt h)
    have hm₁ : 0 ≤ t-(1-ν)*r := by linarith
    have hm₂ : t-(1-ν)*r ≤ 2*ν := by
      linarith only [h2, mul_le_mul_of_nonneg_left hu hν]
    have ht₂ : t ≤ 2*ν := by linarith only [h2,hrν,mul_le_mul_of_nonneg_left hu hν]
    have hm₃ := mul_le_mul (le_max_left (-m) 0) hm₂ hm₁ (le_max_right _ _)
    linarith only [mul_le_mul_of_nonneg_left he ht,hm₃,
      mul_le_mul_of_nonneg_right ht₂ (le_max_right (-Y) 0)]

lemma per_move {ν b ℓ R β : ℝ} {μ r t X m Y : Ω → ℝ}
    (hν : 0 ≤ ν) (hv : 2*ν ≤ 1) (hb : 0 ≤ b) (hμ : ∀ o, 0 ≤ μ o)
    (hr : ∀ o, 0 ≤ r o ∧ r o ≤ ν) (ht : ∀ o, 0 ≤ t o ∧ t o ≤ 1)
    (hm : ∀ o, m o ≤ b) (hx : ∀ o, -b ≤ X o)
    (he : ∀ o, m o - max (-Y o) 0 ≤ X o)
    (hbad : avg μ (fun o => bad ν (r o) (t o)) ≤ R*β)
    (hs : avg μ (fun o => t o*X o - Y o) ≤ ℓ) :
    (1-ν) * avg μ (fun o => r o*m o) ≤
      avg μ Y + ℓ + 2*ν*avg μ (fun o => max (-m o) 0) +
      2*ν*avg μ (fun o => max (-Y o) 0) + 2*b*(R*β) := by
  have h : (1-ν) * avg μ (fun o => r o*m o) ≤
      avg μ Y + avg μ (fun o => t o*X o - Y o) + 2*ν*avg μ (fun o => max (-m o) 0) +
      2*ν*avg μ (fun o => max (-Y o) 0) + 2*b*avg μ (fun o => bad ν (r o) (t o)) := by
    simp only [avg,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro o _
    have hp := pointwise hν hv (hr o).1 (hr o).2 (ht o).1 (ht o).2 hb (hm o) (hx o) (he o)
    linarith only [mul_le_mul_of_nonneg_left hp (hμ o)]
  linarith only [h,hs,mul_le_mul_of_nonneg_left hbad (show 0 ≤ 2*b by positivity)]

lemma loss_bounds {I : Type} [Fintype I] {μ F : Ω → ℝ} {Y m : Ω → I → ℝ}
    {ℓ R K V : ℝ} (hμ : ∀ o, 0 ≤ μ o) (hF : avg μ F ≤ R*K*V)
    (hY : ∀ o, (∑ i, max (Y o i) 0) ≤ F o)
    (hm : ∀ o, (∑ i, max (-m o i) 0) ≤ F o)
    (hd : ∀ i, -ℓ ≤ avg μ (fun o => Y o i)) :
    (∑ i, avg μ (fun o => Y o i)) ≤ R*K*V ∧
    (∑ i, avg μ (fun o => max (-Y o i) 0)) ≤ R*K*V + Fintype.card I * ℓ ∧
    (∑ i, avg μ (fun o => max (-m o i) 0)) ≤ R*K*V := by
  have hpos := mono hμ hY
  have hneg := mono hμ hm
  rw [← av_sum μ univ (fun o i => max (Y o i) 0)] at hpos
  rw [← av_sum μ univ (fun o i => max (-m o i) 0)] at hneg
  refine ⟨le_trans ?_ (hpos.trans hF),?_,hneg.trans hF⟩
  · exact sum_le_sum fun i _ => mono hμ fun o => le_max_left _ _
  have hp (i : I) : avg μ (fun o => max (-Y o i) 0) ≤
      avg μ (fun o => max (Y o i) 0) + ℓ := by
    have eq : avg μ (fun o => max (-Y o i) 0) =
        avg μ (fun o => max (Y o i) 0) - avg μ (fun o => Y o i) := by
      rw [avg,avg,avg,← sum_sub_distrib]
      apply sum_congr rfl
      intro o _
      rw [← mul_sub]
      congr 1
      rcases le_total 0 (Y o i) with h|h
      · rw [max_eq_right (neg_nonpos.mpr h),max_eq_left h,sub_self]
      rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h,zero_sub]
    linarith only [eq,hd i]
  apply (sum_le_sum (s := univ) (fun i _ => hp i)).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  exact add_le_add_left (hpos.trans hF) _

end Tight.SearchBound
#print axioms Tight.SearchBound.per_move
#print axioms Tight.SearchBound.loss_bounds
