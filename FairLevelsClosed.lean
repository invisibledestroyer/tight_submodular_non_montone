import FairLevels
import Mathlib.Algebra.Order.Floor.Ring

namespace Tight.Fair
open Finset
variable {N : ℕ}

/-- A strict shared-threshold comparison makes the closed form a ceiling.
In particular exact dyadic targets do not move. -/
theorem bias_closed (k : ℕ) (t : Fin N) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    bias k x t = (⌈(2:ℝ)^k*x-(t.val:ℝ)/N⌉:ℝ)/(2:ℝ)^k := by
  induction k generalizing x with
  | zero =>
    have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt t.isLt
    have ht : (t.val:ℝ)/N < 1 := (div_lt_one hn).mpr (by exact_mod_cast t.isLt)
    have h₀ : 0 ≤ (t.val:ℝ)/N := by positivity
    rw [bias,pow_zero,one_mul,div_one]
    split
    · rename_i h
      have he : ⌈x-(t.val:ℝ)/N⌉ = 1 := by
        rw [Int.ceil_eq_iff,Int.cast_one]
        constructor <;> linarith only [h,h₀,hx.2]
      rw [he,Int.cast_one]
    rename_i h
    have he : ⌈x-(t.val:ℝ)/N⌉ = 0 := by
      rw [Int.ceil_eq_iff,Int.cast_zero]
      constructor <;> linarith only [h,ht,hx.1]
    rw [he,Int.cast_zero]
  | succ k ih =>
    rw [bias,pow_succ]
    split
    · rename_i hl
      rw [ih (x := 2*x) (by constructor <;> linarith only [hx.1,hl]),mul_assoc]
      ring
    rename_i hu
    have he : (2:ℝ)^k*2*x-(t.val:ℝ)/N =
        (2:ℝ)^k*(2*x-1)-(t.val:ℝ)/N + ↑((2:ℤ)^k) := by
      push_cast
      ring
    rw [he,Int.ceil_add_intCast,Int.cast_add,Int.cast_pow,Int.cast_ofNat,
      ih (x := 2*x-1) (by constructor <;> linarith only [hx.2,hu])]
    field_simp
    <;> ring

theorem bias_mono (k : ℕ) (t : Fin N) :
    Monotone fun x => bias k x t := by
  induction k with
  | zero =>
    intro x y hxy
    simp only [bias]
    split
    · rename_i hx
      rw [if_pos (hx.trans_le hxy)]
    split <;> simp
  | succ k ih =>
    intro x y hxy
    simp only [bias]
    by_cases hy : y ≤ 1/2
    · rw [if_pos hy,if_pos (hxy.trans hy)]
      exact div_le_div_of_nonneg_right (ih (by linarith only [hxy])) (by norm_num)
    rw [if_neg hy]
    split
    · linarith only [(bias_unit k (2*x) t).2,(bias_unit k (2*y-1) t).1]
    exact div_le_div_of_nonneg_right
      (add_le_add_right (ih (by linarith only [hxy])) _) (by norm_num)

theorem bias_antitone (k : ℕ) (x : ℝ) :
    Antitone (bias (N := N) k x) := by
  induction k generalizing x with
  | zero =>
    intro i j hij
    rw [bias,bias]
    have ht : (i.val:ℝ)/N ≤ (j.val:ℝ)/N :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg _)
    split
    · rename_i h
      rw [if_pos (ht.trans_lt h)]
    split <;> simp
  | succ k ih =>
    intro i j hij
    rw [bias,bias]
    split
    · exact div_le_div_of_nonneg_right (ih _ hij) (by norm_num)
    exact div_le_div_of_nonneg_right (add_le_add_right (ih _ hij) _) (by norm_num)

end Tight.Fair
#print axioms Tight.Fair.bias_closed
#print axioms Tight.Fair.bias_mono
#print axioms Tight.Fair.bias_antitone
