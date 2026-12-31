import StageResidual

namespace Tight.Packing
open Finset Tight.Greedy Tight.Outer

variable {n : ℕ} {M : Mat n} {x : Vec n}

theorem hull_fits (hx : Hull M x) : Fits M.ind x := by
  intro Y
  induction hx with
  | @point A ha =>
    refine ⟨Y ∩ A,inter_subset_left,M.down inter_subset_right ha,?_⟩
    simp only [vertex,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one,le_refl]
  | @mix x y t _ _ ht hu h₁ h₂ =>
    obtain ⟨A,ha,hA,hs⟩ := h₁
    obtain ⟨B,hb,hB,hr⟩ := h₂
    have h : (∑ i ∈ Y, mix x y t i) ≤ (1-t)*A.card+t*B.card := by
      simp only [mix, sum_add_distrib, ← mul_sum, sum_sub_distrib]
      linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hu),
        mul_le_mul_of_nonneg_left hr ht]
    rcases le_total (A.card:ℝ) (B.card:ℝ) with hl|hl
    · exact ⟨B,hb,hB,by linarith only [h,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu)]⟩
    exact ⟨A,ha,hA,by linarith only [h,mul_le_mul_of_nonneg_left hl ht]⟩

end Tight.Packing

namespace Tight.FiniteLP.Stage
open Tight.Greedy Tight.Packing
variable {n : ℕ} (s : Stage) (u : Point (Fin n))
    (M : Mat n) {test : Greedy.Sub n → Bool}
    (ht : ∀ Y, test Y = true ↔ M.ind Y) (hx : Hull M u.real)

include ht hx in
theorem residual_of_hull : Independent (s.res u M.ind) ∧
    Fits (s.res u M.ind) (s.scaled u) ∧
    (∀ A, s.resTest u test A = true ↔ s.res u M.ind A) :=
  ⟨s.resIndependent u (ofMat M) ht (hull_fits hx),
    s.resFits u (ofMat M) ht (hull_fits hx), s.resTest_spec u (ofMat M) ht⟩

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.residual_of_hull
