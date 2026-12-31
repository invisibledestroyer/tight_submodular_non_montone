import FairExpect

/-! Given the last threshold, the k layers give exactly the dyadic
conditional marginal. Averaging the last threshold restores the target. -/
noncomputable section
namespace Tight.Fair
open Finset Sampling Compare
variable {I Ω : Type} [DecidableEq I] [Fintype I] [Fintype Ω]
    {l : List I} {δ : ℝ} {μ : Ω → ℚ} {Z : Ω → Finset I} {N : ℕ}

lemma Layer.expect_affine (h : Layer l δ μ Z) (k : ℕ) (x : I → ℝ) (t : Fin N)
    (f : Finset I → ℝ) (a b : ℝ) :
    expect μ Z k x t (fun T => a+b*f T) = a+b*expect μ Z k x t f := by
  have ho : (∑ o, (tapeMass μ k o:ℝ)) = 1 := by exact_mod_cast tapeMass_total h.total k
  unfold expect
  simp only [mul_add,sum_add_distrib,← sum_mul,ho,one_mul]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

lemma Layer.expect_vertex (h : Layer l δ μ Z) (k : ℕ) (x : I → ℝ) (t : Fin N) (i : I) :
    expect μ Z k x t (fun T => vertex T i) = bias k (x i) t := by
  induction k generalizing x with
  | zero => rw [expect_zero]; simp [vertex,bias]
  | succ k ih =>
    rw [expect_succ,bias_next]
    let y := fun j => remBias (x j)
    by_cases hx : x i ≤ 1/2
    · have ha (a : Ω) : expect μ Z k y t (fun T => vertex (gate x (Z a) T) i) =
          vertex (Z a) i * bias k (remBias (x i)) t := by
        simpa only [gate_value,if_pos hx,zero_add,ih,y] using
          h.expect_affine k y t (fun T => vertex T i) 0 (vertex (Z a) i)
      simp only [show (fun j => remBias (x j)) = y from rfl,ha,if_pos hx,← mul_assoc,← sum_mul,h.half]
      ring
    · have ha (a : Ω) : expect μ Z k y t (fun T => vertex (gate x (Z a) T) i) =
          vertex (Z a) i + (1-vertex (Z a) i) * bias k (remBias (x i)) t := by
        simpa only [gate_value,if_neg hx,ih,y] using
          h.expect_affine k y t (fun T => vertex T i) (vertex (Z a) i) (1-vertex (Z a) i)
      simp only [show (fun j => remBias (x j)) = y from rfl,ha,if_neg hx,mul_add,
        sum_add_distrib,← mul_assoc,← sum_mul,mul_sub,sum_sub_distrib,mul_one,h.total_real,h.half]
      ring

lemma Layer.shared_mean (h : Layer l δ μ Z) (hN : 0 < N) (k : ℕ)
    {x : I → ℝ} (hx : ∀ i, ThresholdLaw.Level N (x i)) (i : I) :
    marginal (fun w => (sharedMass N k μ w:ℝ)) (sharedSet k Z x) i = x i := by
  have he := sum_shared μ k (fun w : Fin N × (Fin k → Ω) => vertex (sharedSet k Z x w) i)
  change _ = (1/(N:ℝ)) * ∑ t : Fin N, expect μ Z k x t (fun T => vertex T i) at he
  simp_rw [h.expect_vertex] at he
  rw [bias_mean hN k (hx i)] at he
  simpa only [marginal,vertex,mul_ite,mul_one,mul_zero] using he

end Tight.Fair
#print axioms Tight.Fair.Layer.shared_mean
