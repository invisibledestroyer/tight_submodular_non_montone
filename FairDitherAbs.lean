import FairDither

namespace Tight.Fair
open Finset
variable {Q : ℕ}

@[simp] lemma dither_zero (Q : ℕ) (t : Fin Q) : dither Q 0 t = 0 := by
  apply dither_eq (Nat.zero_lt_of_lt t.isLt)
  · simp
  simp

lemma dither_abs_sum (hQ : 0 < Q) (x : ℤ) :
    ∑ t : Fin Q, |dither Q x t| = |x| := by
  rcases le_total 0 x with hx | hx
  · have h (t : Fin Q) : 0 ≤ dither Q x t :=
      (dither_zero Q t).ge.trans (dither_mono Q t hx)
    simp_rw [abs_of_nonneg (h _),dither_sum hQ,abs_of_nonneg hx]
  have h (t : Fin Q) : dither Q x t ≤ 0 :=
    (dither_mono Q t hx).trans (dither_zero Q t).le
  simp_rw [abs_of_nonpos (h _),sum_neg_distrib,dither_sum hQ,abs_of_nonpos hx]

theorem dither_abs_mean (hQ : 0 < Q) (x : ℤ) :
    (∑ t : Fin Q, (1/(Q:ℝ))*((dither Q x t).natAbs:ℝ)) = (x.natAbs:ℝ)/Q := by
  simp only [Nat.cast_natAbs]
  rw [← mul_sum,← Int.cast_sum,dither_abs_sum hQ,one_div_mul_eq_div]

end Tight.Fair
#print axioms Tight.Fair.dither_abs_mean
