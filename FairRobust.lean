import FairLayer

/-! Add the missing mass of a rational subprobability equally to the
empty and full sets. Their atoms have their own labels, so no test for
duplicate outcomes is needed. -/
namespace Tight.Fair
open Finset
variable {I Ω : Type} [Fintype I] [Fintype Ω]

def robustMass (q : Ω → ℚ) : Ω ⊕ Bool → ℚ
  | .inl o => q o
  | .inr _ => (1 - ∑ o, q o)/2

def robustSet (Z : Ω → Finset I) : Ω ⊕ Bool → Finset I
  | .inl o => Z o
  | .inr b => if b then univ else ∅

theorem robustMass_total (q : Ω → ℚ) : ∑ w, robustMass q w = 1 := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [robustMass]
  ring

theorem robustMass_nn {q : Ω → ℚ} (h : ∀ o, 0 ≤ q o) (hs : ∑ o, q o ≤ 1)
    (w : Ω ⊕ Bool) : 0 ≤ robustMass q w := by
  cases w with
  | inl o => exact h o
  | inr => exact div_nonneg (sub_nonneg.mpr hs) (by norm_num)

theorem robust_sum (q : Ω → ℚ) (Z : Ω → Finset I) (f : Finset I → ℝ) :
    (∑ w, (robustMass q w:ℝ) * f (robustSet Z w)) =
      (∑ o, (q o:ℝ) * f (Z o)) +
        (1 - ∑ o, (q o:ℝ))/2 * (f univ + f ∅) := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  simp [robustMass,robustSet,mul_add]

end Tight.Fair
#print axioms Tight.Fair.robustMass_total
#print axioms Tight.Fair.robustMass_nn
#print axioms Tight.Fair.robust_sum
