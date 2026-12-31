import FairLayer
import FairTape
import FairGate

/-! Replacing k independent fair layers by k copies of an associated
finite test law loses at most the factor (1-δ)^k. The residual threshold
is held fixed throughout the induction. -/
noncomputable section
namespace Tight.Fair
open Finset Sampling Compare
variable {I Ω : Type} [DecidableEq I] [Fintype I] [Fintype Ω]
    {l : List I} {δ : ℝ} {μ : Ω → ℚ} {Z : Ω → Finset I} {N : ℕ}

def expect (μ : Ω → ℚ) (Z : Ω → Finset I) (k : ℕ) (x : I → ℝ) (t : Fin N)
    (f : Finset I → ℝ) := ∑ o, (tapeMass μ k o:ℝ)*f (tapeSet Z k x t o)

lemma expect_zero (x : I → ℝ) (t : Fin N) (f : Finset I → ℝ) :
    expect μ Z 0 x t f = f (univ.filter fun i => (t.val:ℝ)/N < x i) := by
  simp [expect,tapeMass,tapeSet,out_base]

lemma expect_succ (k : ℕ) (x : I → ℝ) (t : Fin N) (f : Finset I → ℝ) :
    expect μ Z (k+1) x t f =
      ∑ a, (μ a:ℝ)*expect μ Z k (fun i => remBias (x i)) t
        (fun T => f (gate x (Z a) T)) := by
  unfold expect
  rw [sum_tape_succ μ k (fun o => f (tapeSet Z (k+1) x t o))]
  simp only [tapeSet_cons]

lemma Layer.lower_step (h : Layer l δ μ Z) (hl : Full l) (hd : δ ≤ 1)
    (k : ℕ) (x : I → ℝ) (t : Fin N) (f : Finset I → ℝ)
    (hf : Submodular f) (hn : ∀ U, 0 ≤ f U) :
    (1-δ)^k * draw l (fun i => bias k (x i) t) f ≤ expect μ Z k x t f := by
  induction k generalizing f x with
  | zero =>
    let A := univ.filter fun i => (t.val:ℝ)/N < x i
    have he : (fun i => bias 0 (x i) t) = vertex A := by funext i; simp [vertex,A,bias]
    rw [expect_zero,pow_zero,one_mul,he,at_vertex,
      inter_eq_right.mpr (show A ⊆ l.toFinset from fun i _ => List.mem_toFinset.mpr (hl.2 i))]
  | succ k ih =>
    let y := fun i => bias k (remBias (x i)) t
    have hy : ProbVec y := fun _ => bias_unit _ _ _
    let G := fun A T => f (gate x A T)
    let g := fun A => draw l y (G A)
    have hg : Submodular g := avg_sub (G := G) hy (fun T => gate_submod_left x T hf)
    have hn' : ∀ A, 0 ≤ g A := fun A => draw_nonneg (fun _ => hn _) hy
    have hstep := mul_le_mul_of_nonneg_left (h.lower g hg hn') (pow_nonneg (sub_nonneg.mpr hd) k)
    have he : draw l (fun _ => 1/2) g = draw l (fun i => bias (k+1) (x i) t) f := by
      simp only [bias_next]
      exact gate_draw hl x y f
    rw [he,← mul_assoc,← pow_succ] at hstep
    refine hstep.trans ?_
    rw [expect_succ,mul_sum]
    apply sum_le_sum
    intro a _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (ih _ _ (gate_submod_right x (Z a) hf) (fun _ => hn _)) (h.nn_real a)

end Tight.Fair
#print axioms Tight.Fair.Layer.lower_step
