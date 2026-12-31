import Flatten
import Mathlib.Data.Real.Sqrt

/-! The squared distance between the two arms of a hidden instance.
All estimates are polynomial in the ambient dimension and are valid
on the paired diagonal as well. -/
noncomputable section
namespace Tight.Smoothing
open Finset Hessian Blocks

variable {I S : Type} [Fintype I]

/-- Smooth radius parameter for the scalar logarithmic cutoff. -/
def R (x : Pair I) : ℝ := ∑ i, (x.1 i - x.2 i)^2

omit [Fintype I] in
private theorem line_deriv (x u : Pair I) (i : I) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (x + s • u).1 i - (x + s • u).2 i)
      (u.1 i - u.2 i) t := by
  have h1 := ((hasDerivAt_id' t).mul_const (u.1 i)).const_add (x.1 i)
  have h2 := ((hasDerivAt_id' t).mul_const (u.2 i)).const_add (x.2 i)
  simpa using h1.sub h2

/-- First and mixed second directional derivatives, on all real lines. -/
def dR (I : Type) [Fintype I] : Along (R (I := I)) where
  first x u := ∑ i, 2 * (x.1 i - x.2 i) * (u.1 i - u.2 i)
  second _ u v := ∑ i, 2 * (u.1 i - u.2 i) * (v.1 i - v.2 i)
  deriv x u t _ := by
    unfold R
    apply HasDerivAt.fun_sum
    intro i _
    have h := line_deriv x u i t
    simp only [sq]
    convert h.mul h using 1
    ring
  deriv_first x u v t _ := by
    apply HasDerivAt.fun_sum
    intro i _
    exact ((line_deriv x u i t).const_mul 2).mul_const _

theorem R_nonneg (x : Pair I) : 0 ≤ R x := sum_nonneg (fun _ _ => sq_nonneg _)

theorem R_far (I : Type) [Fintype I] [Nonempty I] : 1 ≤ R ((1,0) : Pair I) := by
  simpa [R] using (show (1 : ℝ) ≤ Fintype.card I by exact_mod_cast Fintype.card_pos)

theorem R_near (I : Type) [Fintype I] (δ : ℝ) (hδ : 0 < δ) :
    ∃ ζ > (0 : ℝ), ∀ x : Pair I, (∀ i, |x.1 i - x.2 i| < ζ) → R x < δ := by
  have hpos : 0 < (Fintype.card I : ℝ) + 1 := by positivity
  have ht := div_pos hδ hpos
  refine ⟨Real.sqrt (δ / (Fintype.card I + 1)), Real.sqrt_pos.mpr ht, ?_⟩
  intro x hx
  have he (i : I) : (x.1 i - x.2 i)^2 ≤ δ / (Fintype.card I + 1) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hx i).le 2
    rwa [sq_abs, Real.sq_sqrt ht.le] at h
  have hs := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_const, card_univ, nsmul_eq_mul] at hs
  apply hs.trans_lt
  linarith only [ht, div_mul_cancel₀ δ hpos.ne']


private theorem diff_mass {u : Pair I} (hu : 0 ≤ u) :
    (∑ i, |u.1 i - u.2 i|) ≤ mass u := by
  rw [mass, Fintype.sum_sum_type, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  change |u.1 i - u.2 i| ≤ u.1 i + u.2 i
  simpa only [abs_of_nonneg (show 0 ≤ u.1 i from hu.1 i),
    abs_of_nonneg (show 0 ≤ u.2 i from hu.2 i)] using abs_sub (u.1 i) (u.2 i)

private theorem diff_R (x : Pair I) (i : I) :
    |x.1 i - x.2 i| ≤ Real.sqrt (R x) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact single_le_sum (f := fun j => (x.1 j - x.2 j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

private theorem deriv_bound (x u : Pair I) (hu : 0 ≤ u) {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ i, |x.1 i - x.2 i| ≤ C) :
    |∑ i, 2 * (x.1 i - x.2 i) * (u.1 i - u.2 i)| ≤ 2 * C * mass u := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (diff_mass hu) (by positivity : 0 ≤ 2 * C))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hx i) (by norm_num)) (abs_nonneg _)

variable [Fintype S] [AddGroup S]

/-- On each pair the two residual magnitudes add up exactly to
the absolute difference, independently of the mixing weight. -/
private theorem pair_identity {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (x y : ℝ) :
    |x - (q * x + (1 - q) * y)| + |y - (q * x + (1 - q) * y)| = |x - y| := by
  rw [show x - (q*x + (1-q)*y) = (1-q)*(x-y) by ring,
    show y - (q*x + (1-q)*y) = q*(y-x) by ring, abs_mul, abs_mul,
    abs_of_nonneg hq.1, abs_of_nonneg (sub_nonneg.mpr hq.2), abs_sub_comm y x]
  ring

theorem radius_eq (H : I → Finset S) (x : Pair I) :
    radius H x = ∑ i, |x.1 i - x.2 i| := by
  rw [radius, size, Fintype.sum_sum_type, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => pair_identity (density_bounds (H i)) (x.1 i) (x.2 i)

theorem R_bounds (H : I → Finset S) :
    ∃ L ≥ (0 : ℝ), ∀ x : Pair I, radius H x ^ 2 ≤ L * R x ∧
      ∀ u v : Pair I, 0 ≤ u → 0 ≤ v →
        |(dR I).first x u| * radius H x ≤ L * mass u * R x ∧
        |(dR I).second x u v| * (radius H x)^2 ≤ L * mass u * mass v * R x := by
  let k := (Fintype.card I : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  refine ⟨2 * k^2 + 2 * k, by positivity, ?_⟩
  intro x
  have hx := R_nonneg x
  have hr : 0 ≤ radius H x := by
    rw [radius_eq]
    exact sum_nonneg (fun _ _ => abs_nonneg _)
  have hrad : radius H x ≤ k * Real.sqrt (R x) := by
    rw [radius_eq]
    have h := sum_le_sum (s := univ) (fun i _ => diff_R x i)
    rwa [sum_const, card_univ, nsmul_eq_mul] at h
  have hs : radius H x ^ 2 ≤ k^2 * R x := by
    have h := pow_le_pow_left₀ hr hrad 2
    rwa [mul_pow, Real.sq_sqrt hx] at h
  refine ⟨hs.trans (mul_le_mul_of_nonneg_right (by linarith only [hk, sq_nonneg k]) hx), ?_⟩
  intro u v hu hv
  have hmu := mass_nonneg hu
  have hmv := mass_nonneg hv
  have hd : |(dR I).first x u| ≤ 2 * Real.sqrt (R x) * mass u :=
    deriv_bound x u hu (Real.sqrt_nonneg _) (diff_R x)
  have hdd : |(dR I).second x u v| ≤ 2 * mass u * mass v :=
    deriv_bound u v hv hmu (fun i => (single_le_sum
      (f := fun j => |u.1 j - u.2 j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
      (diff_mass hu))
  constructor
  · apply (mul_le_mul hd hrad hr (by positivity)).trans
    calc
      _ = 2 * k * mass u * Real.sqrt (R x)^2 := by ring
      _ ≤ _ := by
        rw [Real.sq_sqrt hx]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hmu) hx
  · apply (mul_le_mul hdd hs (sq_nonneg _) (by positivity)).trans
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg hk hmu) hmv) hx]

end Tight.Smoothing

#print axioms Tight.Smoothing.R_bounds
#print axioms Tight.Smoothing.R_near
#print axioms Tight.Smoothing.R_far
