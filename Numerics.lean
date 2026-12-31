import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rigorous enclosures of the real constants in the note. -/
namespace RatioBounds
noncomputable section

def E : ℝ := Real.exp (-(1/2 : ℝ))
def q : ℝ := Real.sqrt ((2 - 3*E)/(2 - 2*E))
def τ : ℝ := 2*q*(1-q)
def β : ℝ := 4*τ/(1+6*τ+τ^2)

/-- Taylor bound via Mathlib's expNear. The four proof steps follow
Mathlib.Analysis.Complex.ExponentialBounds, Real.exp_one_near_20
(Copyright 2020 Joseph Myers, Apache 2.0, authors Mario Carneiro
and Joseph Myers). -/
private theorem expBound : |Real.exp 1 - 363916618873 / 133877442384| ≤ 1 / 10 ^ 20 := by
  apply Real.exp_approx_start
  iterate 21 refine Real.exp_1_approx_succ_eq (by norm_num1; rfl) (by norm_cast) ?_
  refine Real.exp_approx_end' _ (by norm_num1; rfl) _ (by norm_cast) (by simp) ?_
  norm_num1

theorem eBounds : 0.606530659712633423 < E ∧ E < 0.606530659712633424 := by
  have ht := abs_le.mp expBound
  have he : 0 < E := Real.exp_pos _
  have hs : E^2 = 1 / Real.exp 1 := by
    unfold E
    rw [sq, ← Real.exp_add, show -(1/2:ℝ) + -(1/2) = -1 by norm_num,
      Real.exp_neg, one_div]
  have hp := Real.exp_pos 1
  have h1 : (0.606530659712633423:ℝ)^2 < E^2 := by
    rw [hs, lt_div_iff₀ hp]
    linarith only [ht.2]
  have h2 : E^2 < (0.606530659712633424:ℝ)^2 := by
    rw [hs, div_lt_iff₀ hp]
    linarith only [ht.1]
  constructor <;> nlinarith

theorem qBounds : 0.47880367451764699 < q ∧ q < 0.47880367451764702 := by
  obtain ⟨h1,h2⟩ := eBounds
  have hd : 0 < 2 - 2*E := by linarith
  have hn : 0 ≤ (2 - 3*E)/(2 - 2*E) := div_nonneg (by linarith) hd.le
  unfold q
  constructor
  · rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hd]
    linarith
  · rw [Real.sqrt_lt hn (by norm_num), div_lt_iff₀ hd]
    linarith

theorem tauBounds : 0.49910143157209230 < τ ∧ τ < 0.49910143157209232 := by
  obtain ⟨h1,h2⟩ := qBounds
  have h3 : 0 < 1 - q - 0.47880367451764702 := by linarith
  unfold τ
  constructor
  · nlinarith only [mul_pos (sub_pos.mpr h1) h3, h1]
  · nlinarith only [mul_pos (sub_pos.mpr h2) h3]

theorem betaBounds : 0.47043868138089444 < β ∧ β < 0.47043868138089445 := by
  obtain ⟨h1,h2⟩ := tauBounds
  have hd : 0 < 1+6*τ+τ^2 := by nlinarith [sq_nonneg τ]
  have hl : 0 < 4 - 0.47043868138089444 * (6 + τ + 0.49910143157209230) := by linarith
  have hu : 0 < 4 - 0.47043868138089445 * (6 + τ + 0.49910143157209232) := by linarith
  unfold β
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
  have h3 := mul_pos (sub_pos.mpr h1) hl
  have h4 := mul_pos (sub_pos.mpr h2) hu
  constructor <;> linarith

theorem alphaBounds :
    0.46410161513775458 < 2 * Real.sqrt 3 - 3 ∧
    2 * Real.sqrt 3 - 3 < 0.46410161513775459 := by
  have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have b := Real.sqrt_nonneg 3
  constructor <;> nlinarith

theorem oneSidedBounds :
    0.47730243708238 < 2*(E-E^2) ∧ 2*(E-E^2) < 0.47730243708239 := by
  obtain ⟨h1,h2⟩ := eBounds
  have hl : 0 < E + 0.606530659712633423 := by linarith
  have hu : 0 < E + 0.606530659712633424 := by linarith
  have h3 := mul_pos (sub_pos.mpr h1) hl
  have h4 := mul_pos (sub_pos.mpr h2) hu
  constructor <;> linarith

end
end RatioBounds

#print axioms RatioBounds.betaBounds
#print axioms RatioBounds.alphaBounds
#print axioms RatioBounds.oneSidedBounds
