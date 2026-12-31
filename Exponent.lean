import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From the adaptive transfer bound to an exponential query obstruction

Here m is a common size parameter and D*m is the number of elements.
All coefficients are constant as m grows. The explicit exponent below
is half the decay rate in the fixed-query disagreement estimate.
-/

namespace Tight.Exponent

open Filter Asymptotics

/-- A finite-size estimate. Clearing the error probability contributes
two factors of exp((ζ²/4)m). One pays for the constants and the extra
output test. The other remains as a lower bound for the query count. -/
theorem exp_bound_at {cost m k U ζ c W diag : ℝ}
    (hm : 0 ≤ m) (hk : 0 < k) (hU : 0 < U) (hgap : diag < c * W)
    (hlarge : 2 * (2 * k * U) / (c * W - diag) ≤ Real.exp (ζ ^ 2 / 4 * m))
    (h : c * W ≤ diag + (cost + 1) * (2 * k * Real.exp (-(ζ ^ 2 / 2) * m)) * U) :
    Real.exp (ζ ^ 2 / 4 * m) ≤ cost := by
  have hK : 0 < 2 * k * U := mul_pos (mul_pos zero_lt_two hk) hU
  have hmul : (c * W - diag) * Real.exp (ζ ^ 2 / 2 * m) ≤ (cost + 1) * (2 * k * U) := by
    calc
      _ ≤ (cost + 1) * (2 * k * Real.exp (-(ζ ^ 2 / 2) * m)) * U *
          Real.exp (ζ ^ 2 / 2 * m) :=
        mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr h) (Real.exp_pos _).le
      _ = (cost + 1) * (2 * k * U) *
          (Real.exp (-(ζ ^ 2 / 2) * m) * Real.exp (ζ ^ 2 / 2 * m)) := by ring
      _ = _ := by rw [neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hdouble : 2 * Real.exp (ζ ^ 2 / 4 * m) ≤ cost + 1 := by
    apply le_of_mul_le_mul_right _ hK
    calc
      _ = 2 * (2 * k * U) * Real.exp (ζ ^ 2 / 4 * m) := by ring
      _ ≤ (c * W - diag) * Real.exp (ζ ^ 2 / 4 * m) * Real.exp (ζ ^ 2 / 4 * m) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀' (sub_pos.mpr hgap)).mp hlarge)
          (Real.exp_pos _).le
      _ = (c * W - diag) * Real.exp (ζ ^ 2 / 2 * m) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := hmul
  have hone : 1 ≤ Real.exp (ζ ^ 2 / 4 * m) :=
    Real.one_le_exp (mul_nonneg (div_nonneg (sq_nonneg ζ) (by norm_num)) hm)
  linarith only [hdouble, hone]

/-- Once the guaranteed ratio exceeds the certificate score, the reference
cost grows at least exponentially in the number D*m of elements. -/
theorem eventually_exp_bound (cost : ℕ → ℝ) {D k U ζ c W diag : ℝ}
    (hD : 0 < D) (hk : 0 < k) (hU : 0 < U) (hζ : 0 < ζ) (hgap : diag < c * W)
    (h : ∀ᶠ m : ℕ in atTop, c * W ≤ diag +
      (cost m + 1) * (2 * k * Real.exp (-(ζ ^ 2 / 2) * (m : ℝ))) * U) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ m : ℕ in atTop, Real.exp (γ * (D * (m : ℝ))) ≤ cost m := by
  have hrate : 0 < ζ ^ 2 / 4 := div_pos (sq_pos_of_pos hζ) (by norm_num)
  refine ⟨ζ ^ 2 / 4 / D, div_pos hrate hD, ?_⟩
  have harg : Tendsto (fun m : ℕ => ζ ^ 2 / 4 * (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hrate
  have hlarge : ∀ᶠ m : ℕ in atTop,
      2 * (2 * k * U) / (c * W - diag) ≤ Real.exp (ζ ^ 2 / 4 * (m : ℝ)) :=
    (Real.tendsto_exp_atTop.comp harg).eventually (eventually_ge_atTop _)
  apply (h.and hlarge).mono
  rintro m ⟨hm, hm'⟩
  rw [← mul_assoc, div_mul_cancel₀ _ hD.ne']
  exact exp_bound_at (Nat.cast_nonneg m) hk hU hgap hm' hm

/-- Every fixed real polynomial is negligible compared to a positive
exponential. This proof includes all signs of the coefficients. -/
theorem polynomial_isLittleO_exp {γ : ℝ} (hγ : 0 < γ) (P : Polynomial ℝ) :
    (fun x : ℝ => P.eval x) =o[atTop] (fun x => Real.exp (γ * x)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
    simpa only [Polynomial.eval_monomial] using
      (isLittleO_pow_exp_pos_mul_atTop n hγ).const_mul_left a

/-- The conclusion holds for arbitrary subexponential upper bounds
relative to the particular exponent γ in the lower bound. -/
theorem no_littleO_bound (cost : ℕ → ℝ) {D γ : ℝ} (hD : 0 < D)
    (hlower : ∀ᶠ m : ℕ in atTop, Real.exp (γ * (D * (m : ℝ))) ≤ cost m)
    {F : ℝ → ℝ} (hF : F =o[atTop] (fun x => Real.exp (γ * x))) :
    ¬ ∀ᶠ m : ℕ in atTop, cost m ≤ F (D * (m : ℝ)) := by
  intro hupper
  have hsize : Tendsto (fun m : ℕ => D * (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hD
  have hsmall := (hF.comp_tendsto hsize).def (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨m, hlow, hupp, hhalf⟩ := (hlower.and (hupper.and hsmall)).exists
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hhalf
  have hle := (hlow.trans hupp).trans (le_abs_self _)
  linarith only [hle, hhalf, Real.exp_pos (γ * (D * (m : ℝ)))]

/-- In particular, a fixed constant times a fixed power is impossible. -/
theorem no_polynomial_bound (cost : ℕ → ℝ) {D γ : ℝ} (hD : 0 < D) (hγ : 0 < γ)
    (hlower : ∀ᶠ m : ℕ in atTop, Real.exp (γ * (D * (m : ℝ))) ≤ cost m)
    (A : ℝ) (n : ℕ) :
    ¬ ∀ᶠ m : ℕ in atTop, cost m ≤ A * (D * (m : ℝ)) ^ n :=
  no_littleO_bound cost hD hlower ((isLittleO_pow_exp_pos_mul_atTop n hγ).const_mul_left A)

/-- The same impossibility stated using literal polynomial evaluation. -/
theorem no_polynomial_eval_bound (cost : ℕ → ℝ) {D γ : ℝ} (hD : 0 < D) (hγ : 0 < γ)
    (hlower : ∀ᶠ m : ℕ in atTop, Real.exp (γ * (D * (m : ℝ))) ≤ cost m)
    (P : Polynomial ℝ) :
    ¬ ∀ᶠ m : ℕ in atTop, cost m ≤ P.eval (D * (m : ℝ)) :=
  no_littleO_bound cost hD hlower (polynomial_isLittleO_exp hγ P)

end Tight.Exponent
