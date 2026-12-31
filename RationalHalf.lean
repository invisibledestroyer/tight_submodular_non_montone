import Certificate

/-!
# Strict rational scores tending to one half

The balanced two-variable objective u + v - 2uv is nonnegative but has
vanishing pure second derivatives. Adding a positive rational multiple
of the strict certificate from Certificate.lean fixes both issues.
-/

noncomputable section
namespace Tight.Certificate
open Hardness Set

def halfCore (x : Pair Unit) := x.1 () + x.2 () - 2 * x.1 () * x.2 ()

def halfJ (d : ℚ) (x : Pair Unit) := halfCore x + (d : ℝ) * simple x

private def other (i : Unit ⊕ Unit) (x : Pair Unit) : ℝ :=
  Sum.elim (fun _ => x.2 ()) (fun _ => x.1 ()) i

private lemma core_line (x : Pair Unit) (i : Unit ⊕ Unit) (t : ℝ) :
    halfCore (x + t • axis i) = halfCore x + t * (1 - 2 * other i x) := by
  cases i <;> simp [halfCore, axis, other] <;> ring

private lemma other_line (x : Pair Unit) (i j : Unit ⊕ Unit) (t : ℝ) :
    other i (x + t • axis j) = other i x + t * (if i = j then 0 else 1) := by
  cases i <;> cases j <;> simp [other, axis]

private lemma half_partial (d : ℚ) (i : Unit ⊕ Unit) :
    partialAt (halfJ d) i = fun x =>
      1 - 2 * other i x + (d : ℝ) * (2 * (2 - (x.1 () + x.2 ()))) := by
  funext x
  unfold partialAt halfJ simple
  simp_rw [core_line, axis_sum, pow_two]
  have h := hasDerivAt_id' (0 : ℝ)
  have ha := (h.mul_const (1 - 2 * other i x)).const_add (halfCore x)
  have hb := (h.const_add (x.1 () + x.2 ())).const_sub 2
  exact (ha.add (((hb.mul hb).const_sub 5).const_mul (d : ℝ))).deriv.trans (by ring)

lemma half_hessian (d : ℚ) (i j : Unit ⊕ Unit) (x : Pair Unit) :
    partialAt (partialAt (halfJ d) i) j x =
      -2 * (if i = j then 0 else 1) - 2 * (d : ℝ) := by
  rw [half_partial]
  unfold partialAt
  simp_rw [other_line, axis_sum]
  have h := hasDerivAt_id' (0 : ℝ)
  have ha := ((h.mul_const (if i = j then (0 : ℝ) else 1)).const_add (other i x)).const_mul 2
  have hb := (h.const_add (x.1 () + x.2 ())).const_sub 2
  exact ((ha.const_sub 1).add ((hb.const_mul 2).const_mul (d : ℝ))).deriv.trans (by ring)

def halfCert (d : ℚ) (hd : 0 < d) : Strict Unit where
  q := fun _ => 1/2
  J := halfJ d
  rational := by
    have u := RatPoly.left (I := Unit) ()
    have v := RatPoly.right (I := Unit) ()
    have h : RatPoly halfCore := by
      simpa [halfCore] using (u.add v).sub (((RatPoly.rational 2).mul u).mul v)
    exact h.add ((RatPoly.rational d).mul exampleCert.rational)
  density := fun _ => by norm_num
  pos := by
    intro x hx
    have hu : 0 ≤ x.1 () := hx.1.1 ()
    have hv : 0 ≤ x.2 () := hx.1.2 ()
    have hu' : x.1 () ≤ 1 := hx.2.1 ()
    have hv' : x.2 () ≤ 1 := hx.2.2 ()
    have hc : 0 ≤ halfCore x := by
      unfold halfCore
      linarith only [mul_nonneg hu (sub_nonneg.mpr hv'), mul_nonneg hv (sub_nonneg.mpr hu')]
    exact add_pos_of_nonneg_of_pos hc (mul_pos (by exact_mod_cast hd) (exampleCert.pos x hx))
  hessian := by
    intro i j x _
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    rw [half_hessian]
    split <;> linarith
  balance := by
    intro i w _
    rw [half_partial, half_partial]
    simp [other]
    ring

theorem half_score (d : ℚ) (hd : 0 < d) :
    (1/2 + 4*(d : ℝ)) / (1 + 4*(d : ℝ)) ∈ scores := by
  refine ⟨Unit, inferInstance, inferInstance, inferInstance, halfCert d hd,
    1/2 + 4*(d : ℝ), ⟨?_,?_⟩, ?_⟩
  · exact ⟨fun _ => 1/2, fun _ => by norm_num [halfCert],
      by norm_num [halfCert, halfJ, halfCore, simple]; ring⟩
  · rintro _ ⟨w,hw,rfl⟩
    have h := (hw ()).2
    norm_num [halfCert] at h
    have hc : halfCore (w,w) ≤ 1/2 := by
      unfold halfCore
      nlinarith [sq_nonneg (w () - 1/2)]
    have hs : simple (w,w) ≤ 4 := by
      unfold simple
      nlinarith [sq_nonneg (w () - 1/2)]
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    change halfCore (w,w) + (d : ℝ) * simple (w,w) ≤ _
    linarith only [hc, mul_le_mul_of_nonneg_left hs hd'.le]
  · norm_num [halfCert, halfJ, halfCore, simple]
    ring

/-- The infimum need not itself be attained by a strict certificate. -/
theorem le_half : C ≤ 1/2 := by
  by_contra! hc
  obtain ⟨d,hd,hd'⟩ := exists_rat_btwn (show (0 : ℝ) < (C - 1/2) / 2 by linarith)
  have h := glb.1 (half_score d (by exact_mod_cast hd))
  have h' := (le_div_iff₀ (show 0 < 1 + 4*(d : ℝ) by positivity)).mp h
  linarith only [h',hd',mul_pos (sub_pos.mpr hc) hd]

end Tight.Certificate
