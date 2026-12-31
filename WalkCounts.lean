import WalkGrowth

/-! Explicit bounds for the value and independence requests in one
rounding call on n original coordinates, d atoms and grid size q. -/
namespace Tight.GridRound
open Exec DetRound

lemma width_exp (n : ℕ) : 2 ^ width n ≤ 4 * (n+1)^2 := by
  rw [width,Nat.add_comm _ 2,pow_add,Nat.mul_comm 2,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)) _)

theorem value_calls (q n d : ℕ) : cost q n d valueRate ≤ 16*d*(n+1)^3 := by
  simp only [cost,advanceCost,largestCost,tightCost,gridCost,packCost,pickCost,valueRate,
    mul_zero,mul_one,zero_add,add_zero,work]
  calc
    _ ≤ (2*(n+1)) * (2*(d*(4*(n+1)^2))) :=
      Nat.mul_le_mul (Nat.sub_le _ _) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left d (width_exp n)))
    _ = _ := by ring

theorem independence_calls (q n d : ℕ) :
    cost q n d testRate =
      (2*(n+1)-1) * (2*(q+1)+(n+1)) *
        (n*q * (n*q * (q * (n*q+1)))) := by
  simp only [cost,advanceCost,largestCost,tightCost,gridCost,packCost,pickCost,testRate,
    mul_zero,mul_one,zero_add,work]
  ring

end Tight.GridRound
#print axioms Tight.GridRound.value_calls
#print axioms Tight.GridRound.independence_calls
