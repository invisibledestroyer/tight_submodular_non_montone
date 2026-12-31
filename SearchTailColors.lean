import SearchTail
import PassScales
import ExecMajor

/-! Computable color counts for §6.4. We round the two fixed factors up
once per pass and use a binary logarithm of an integer polynomial in n. -/
namespace Tight.FiniteLP.Stage
open Finset Sampling SearchBound
variable (s : Stage)

def searchScale : ℕ := ⌈2 / (s.g.nu s.η * (s.η / (s.M:ℚ)))^2⌉₊
def searchFactor : ℕ := ⌈20 * s.g.Rpass s.η / s.g.nu s.η⌉₊
def searchLog (n : ℕ) := Nat.log 2 (s.searchFactor * n^2) + 1
def searchColors (n : ℕ) := s.searchLog n * s.searchScale

theorem searchColors_pos (n : ℕ) : 0 < s.searchColors n := by
  have h := s.g.nu_pos s.pos
  have hm := s.Mq
  have hp := s.pos
  unfold searchColors searchLog searchScale
  exact Nat.mul_pos (Nat.succ_pos _) (Nat.ceil_pos.mpr (by positivity))

lemma searchScale_bound {r : ℝ} (hmin : (s.η:ℝ)/s.M ≤ r) :
    1 ≤ ((s.g.nu s.η:ℝ)*r)^2/2 * s.searchScale := by
  let κ := s.g.nu s.η * (s.η / (s.M:ℚ))
  have hp : 0 < κ := mul_pos (s.g.nu_pos s.pos) (div_pos s.pos s.Mq)
  have hc : (2:ℚ) ≤ s.searchScale * κ^2 :=
    (div_le_iff₀ (pow_pos hp 2)).mp (Nat.le_ceil _)
  have hc' : (2:ℝ) ≤ s.searchScale * (κ:ℝ)^2 := by exact_mod_cast hc
  have hκ : (κ:ℝ) ≤ (s.g.nu s.η:ℝ)*r := by
    simp only [κ,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast]
    exact mul_le_mul_of_nonneg_left hmin (by exact_mod_cast (s.g.nu_pos s.pos).le)
  have hsq := pow_le_pow_left₀ (by exact_mod_cast hp.le : (0:ℝ) ≤ κ) hκ 2
  linarith only [hc',mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg s.searchScale)]

lemma searchLog_bound (n : ℕ) :
    20 * (s.g.Rpass s.η:ℝ) * (n:ℝ)^2 ≤
      (s.g.nu s.η:ℝ) * Real.exp (s.searchLog n:ℝ) := by
  have hν := s.g.nu_pos s.pos
  have hc : 20 * s.g.Rpass s.η ≤ s.searchFactor * s.g.nu s.η :=
    (div_le_iff₀ hν).mp (Nat.le_ceil _)
  have hc' : 20 * (s.g.Rpass s.η:ℝ) ≤ s.searchFactor * (s.g.nu s.η:ℝ) := by
    exact_mod_cast hc
  have hj : (s.searchFactor:ℝ) * (n:ℝ)^2 ≤ 2^s.searchLog n := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2)
      (s.searchFactor*n^2)).le
  have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hj' : (s.searchFactor:ℝ) * (n:ℝ)^2 ≤ Real.exp (s.searchLog n:ℝ) := by
    have h := hj.trans (pow_le_pow_left₀ (by norm_num) h₂ _)
    rwa [← Real.exp_nat_mul,mul_one] at h
  linarith only [mul_le_mul_of_nonneg_right hc' (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left hj' (by exact_mod_cast hν.le : (0:ℝ) ≤ s.g.nu s.η)]

/-- The probability of the bad set for each grid point is at most β in (6.8). -/
theorem search_tail (n : ℕ) (hn : 0 < n) {l : List (Fin (s.searchColors n))}
    (hl : Full l) {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) (hmin : (s.η:ℝ)/s.M ≤ r) :
    (∑ O, mass l (fun _ => r) O *
      bad (s.g.nu s.η) r (LocalBound.fraction O)) ≤
      (s.g.nu s.η:ℝ) / (10*(s.g.Rpass s.η:ℝ)*(n:ℝ)^2) := by
  have hν : (0:ℝ) < s.g.nu s.η := by exact_mod_cast s.g.nu_pos s.pos
  have hR : (0:ℝ) < s.g.Rpass s.η := by exact_mod_cast s.g.Rpass_pos s.pos
  have hd : (0:ℝ) < 10*(s.g.Rpass s.η:ℝ)*(n:ℝ)^2 := by positivity
  apply (SearchBound.tail hl (s.searchColors_pos n) hν.le hr).trans
  have h : (s.searchLog n:ℝ) ≤ ((s.g.nu s.η:ℝ)*r)^2/2 * s.searchColors n := by
    rw [searchColors,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left (s.searchScale_bound hmin)
      (Nat.cast_nonneg (s.searchLog n))]
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) hd]
  linarith only [s.searchLog_bound n,mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hν.le]

open Tight.Exec Major

/-- The fixed-pass number of colors and the entire enumeration are polynomially bounded. -/
theorem major_searchColors : Major s.searchColors ∧
    Major (fun n => Fintype.card (Finset (Fin (s.searchColors n)))) := by
  have hm := ((const s.searchFactor).mul (size.pow 2)).add (const 1)
  refine ⟨(hm.mul (const s.searchScale)).le ?_,((hm.mul (const 2)).pow s.searchScale).le ?_⟩
  · intro n
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.log_le_self _ _) 1)
  intro n
  rw [Fintype.card_finset,Fintype.card_fin,searchColors,pow_mul,searchLog,pow_succ]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right 2 (Nat.pow_log_le_add_one _ _)) _

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.searchColors_pos
#print axioms Tight.FiniteLP.Stage.search_tail
#print axioms Tight.FiniteLP.Stage.major_searchColors
