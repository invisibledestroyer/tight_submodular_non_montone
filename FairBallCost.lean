import FairBallEnum

/-! Number of recursive calls made by the remaining-budget enumeration.
Every visited prefix extends to an admissible full word by appending zeros. -/
namespace Tight.Fair.Ball
open Finset

def visits : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n => 1 + ∑ c : Digit n, visits k (n-(decode c).natAbs)

lemma split_budget (n : ℕ) : (∑ c : Digit n, 2^(n-(decode c).natAbs)) ≤ 3 * 2^n := by
  have he (c : Digit n) : (2:ℚ)^(n-(decode c).natAbs) = weight c * 2^n := by
    rw [weight,div_pow,one_pow,one_div,inv_mul_eq_div,eq_div_iff (by positivity),
      ← pow_add,Nat.sub_add_cancel (decode_bound c)]
  have hb : (∑ c : Digit n, (2:ℚ)^(n-(decode c).natAbs)) ≤ 3 * 2^n := by
    simp_rw [he,← sum_mul]
    exact mul_le_mul_of_nonneg_right (weight_sum _) (by positivity)
  exact_mod_cast hb

lemma visits_bound (k n : ℕ) : visits k n ≤ (k+1)*3^k*2^n := by
  induction k generalizing n with
  | zero => simpa [visits] using (Nat.one_le_pow n 2 (by decide : 0 < 2))
  | succ k ih =>
    rw [visits]
    have hs := sum_le_sum (s := univ) (fun (c : Digit n) _ => ih (n-(decode c).natAbs))
    rw [← mul_sum] at hs
    have hh := hs.trans (Nat.mul_le_mul_left _ (split_budget n))
    have hp : 1 ≤ 3^(k+1)*2^n := by
      exact one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ _ (by decide))
        (Nat.one_le_pow _ _ (by decide))
    refine (Nat.add_le_add hp hh).trans_eq ?_
    rw [pow_succ]
    ring

theorem grid_visits (k L : ℕ) :
    visits k (L*k) ≤ (k+1)*(3*2^L)^k := by
  simpa only [mul_pow,← pow_mul,mul_assoc] using visits_bound k (L*k)

end Tight.Fair.Ball
#print axioms Tight.Fair.Ball.grid_visits
