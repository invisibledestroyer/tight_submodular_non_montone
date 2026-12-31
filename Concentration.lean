import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A counting bound for hidden partitions

One independent seed is used for each of the m miniblocks. The seeds can
be tuples of choices shared by any number of public blocks. All counts
are over the finite uniform sample space, without normalization.
-/

open Finset
namespace Tight.Concentration

variable {S : Type*} [Fintype S] {m : ℕ}

/-- The chord on [-1,1] and the zero sum bound each exponential moment. -/
theorem one_draw (X : S → ℝ) (hzero : ∑ s, X s = 0) (hb : ∀ s, |X s| ≤ 1) (t : ℝ) :
    ∑ s, Real.exp (X s * t) ≤ (Fintype.card S : ℝ) * Real.exp (t^2 / 2) := by
  calc
    _ ≤ ∑ s, (Real.cosh t + X s * Real.sinh t) :=
      sum_le_sum (fun s _ => Real.exp_mul_le_cosh_add_mul_sinh (hb s) t)
    _ = (Fintype.card S : ℝ) * Real.cosh t := by
      rw [sum_add_distrib, ← sum_mul, hzero, zero_mul, add_zero, sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq t) (Nat.cast_nonneg _)

/-- Product expansion accounts for all choices of the m independent seeds. -/
theorem mgf (X : Fin m → S → ℝ) (hzero : ∀ i, ∑ s, X i s = 0)
    (hb : ∀ i s, |X i s| ≤ 1) (t : ℝ) :
    ∑ ω : Fin m → S, Real.exp ((∑ i, X i (ω i)) * t) ≤
      (Fintype.card (Fin m → S) : ℝ) * Real.exp ((m : ℝ) * (t^2 / 2)) := by
  calc
    _ = ∑ ω : Fin m → S, ∏ i, Real.exp (X i (ω i) * t) := by
      apply sum_congr rfl
      intro ω _
      rw [sum_mul, Real.exp_sum]
    _ = ∏ i, ∑ s, Real.exp (X i s * t) :=
      (Fintype.prod_sum (κ := fun _ : Fin m => S) (fun i s => Real.exp (X i s * t))).symm
    _ ≤ ∏ _ : Fin m, ((Fintype.card S : ℝ) * Real.exp (t^2/2)) := by
      exact prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => (Real.exp_pos _).le))
        (fun i _ => one_draw (X i) (hzero i) (hb i) t)
    _ = _ := by
      rw [prod_const, card_univ, Fintype.card_fin, mul_pow, Fintype.card_fun,
        Fintype.card_fin, Nat.cast_pow, Real.exp_nat_mul]

/-- At least one exponential is large whenever the absolute value is large. -/
private theorem tail_test {a x t : ℝ} (ht : 0 ≤ t) (ha : a ≤ |x|) :
    Real.exp (a*t) ≤ Real.exp (x*t) + Real.exp (x*(-t)) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at ha
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha ht)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · rw [abs_of_nonpos hx] at ha
    have h := mul_le_mul_of_nonneg_right ha ht
    rw [neg_mul, ← mul_neg] at h
    exact (Real.exp_le_exp.mpr h).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- Two-sided Hoeffding bound for independent draws from a finite uniform space. -/
theorem two_sided (X : Fin m → S → ℝ) (hzero : ∀ i, ∑ s, X i s = 0)
    (hb : ∀ i s, |X i s| ≤ 1) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    (((univ : Finset (Fin m → S)).filter (fun ω => ζ * m ≤ |∑ i, X i (ω i)|)).card : ℝ) ≤
      (Fintype.card (Fin m → S) : ℝ) * (2 * Real.exp (-(ζ^2/2) * m)) := by
  let B := (univ : Finset (Fin m → S)).filter (fun ω => ζ * m ≤ |∑ i, X i (ω i)|)
  let g := fun (t : ℝ) (ω : Fin m → S) => Real.exp ((∑ i, X i (ω i)) * t)
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (ζ * m * ζ))).mp
  calc
    _ = ∑ _ω ∈ B, Real.exp (ζ * m * ζ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ ω ∈ B, (g ζ ω + g (-ζ) ω) :=
      sum_le_sum (fun _ hω => tail_test hζ (mem_filter.mp hω).2)
    _ ≤ ∑ ω, (g ζ ω + g (-ζ) ω) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ B)
        (fun _ _ _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = (∑ ω, g ζ ω) + ∑ ω, g (-ζ) ω := sum_add_distrib
    _ ≤ (Fintype.card (Fin m → S) : ℝ) * Real.exp ((m : ℝ) * (ζ^2/2)) +
        (Fintype.card (Fin m → S) : ℝ) * Real.exp ((m : ℝ) * ((-ζ)^2/2)) :=
      add_le_add (mgf X hzero hb ζ) (mgf X hzero hb (-ζ))
    _ = _ := by
      rw [neg_sq, mul_assoc _ (2 * _) _, mul_assoc (2 : ℝ), ← Real.exp_add,
        show -(ζ^2/2) * (m : ℝ) + ζ * m * ζ = (m : ℝ) * (ζ^2/2) by ring]
      ring

/-- A union bound across all public blocks. The functions of each individual
seed need not be independent. -/
theorem many {I : Type*} [Fintype I] (X : I → Fin m → S → ℝ)
    (hzero : ∀ j i, ∑ s, X j i s = 0) (hb : ∀ j i s, |X j i s| ≤ 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ) :
    (((univ : Finset (Fin m → S)).filter
      (fun ω => ∃ j, ζ * m ≤ |∑ i, X j i (ω i)|)).card : ℝ) ≤
      (Fintype.card (Fin m → S) : ℝ) * (2 * (Fintype.card I : ℝ) *
        Real.exp (-(ζ^2/2) * m)) := by
  classical
  let B := fun j : I =>
    (univ : Finset (Fin m → S)).filter (fun ω => ζ * m ≤ |∑ i, X j i (ω i)|)
  have hsub :
      (univ : Finset (Fin m → S)).filter (fun ω => ∃ j, ζ*m ≤ |∑ i, X j i (ω i)|) ⊆
        univ.biUnion B := by
    intro ω hω
    obtain ⟨j, hj⟩ := (mem_filter.mp hω).2
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  calc
    _ ≤ ((∑ j, (B j).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ j, ((B j).card : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ _j : I, (Fintype.card (Fin m → S) : ℝ) * (2 * Real.exp (-(ζ^2/2)*m)) :=
      sum_le_sum (fun j _ => two_sided (X j) (hzero j) (hb j) hζ)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

end Tight.Concentration
