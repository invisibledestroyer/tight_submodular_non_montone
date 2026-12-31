import ExecIdeal

namespace Tight.Exec
open Tight.FiniteLP Tight.Packing
variable {η : ℚ} {gs : List Mesh} (h : LowerValid η gs)

def valueRate : Rate := ⟨0,1,0⟩
def coinRate : Rate := ⟨0,0,1⟩
def testRate : Rate := ⟨1,0,0⟩

lemma value_budget (n : ℕ) :
    idealCost h valueRate n =
      n+1 + (ticks h n)^2*(h.countY*2 + n*h.unitCost valueRate 0 + 2) := by
  simp [idealCost,optimizeCost,iterationCost,LowerValid.candidateCost,mergeCost,
    stepCost,planCost,advanceCost,LowerValid.unitCost,Stage.probeCost,valueRate]

def tickFactor := 4*h.scaleQ/η + 1

lemma ticks_bound {n : ℕ} (hn : 0 < n) : (ticks h n:ℝ) ≤ (tickFactor h:ℝ)*n^2 := by
  have hn' : (1:ℚ) ≤ n := by exact_mod_cast hn
  have hh : (1:ℚ) ≤ (n:ℚ)^2 := one_le_pow₀ hn'
  have hη := h.1
  have hp := h.scale_pos
  have he : (ticks h n:ℚ) ≤ tickFactor h * (n:ℚ)^2 := by
    apply (Nat.ceil_lt_add_one (show 0 ≤ 4*h.scaleQ*(n:ℚ)^2/η by positivity)).le.trans
    rw [tickFactor,add_mul,one_mul,div_mul_eq_mul_div]
    exact add_le_add le_rfl hh
  simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_pow] using
    (Rat.cast_le (K := ℝ)).mpr he

def valFactor := 2 + (tickFactor h)^2 *
    (h.countY*2 + (h.unitCost valueRate 0:ℚ) + 2)

theorem value_bound {n : ℕ} (hn : 0 < n) :
    (idealCost h valueRate n:ℝ) ≤ (valFactor h:ℝ)*n^5 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hi : (n:ℝ)+1 ≤ 2*n^5 := by
    have h₁ : (n:ℝ) ≤ (n:ℝ)^5 := by
      simpa using pow_le_pow_right₀ hn' (show 1 ≤ 5 by decide)
    linarith
  have hh : (h.countY:ℝ)*2 + n*(h.unitCost valueRate 0:ℝ) + 2 ≤
      ((h.countY:ℝ)*2 + h.unitCost valueRate 0 + 2)*n := by
    linarith only [hn',mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg h.countY)]
  rw [value_budget,valFactor]
  push_cast
  rw [add_mul]
  apply add_le_add hi
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (ticks_bound h hn) 2)
    hh (by positivity) (by positivity)).trans_eq ?_
  ring

end Tight.Exec
#print axioms Tight.Exec.value_bound
