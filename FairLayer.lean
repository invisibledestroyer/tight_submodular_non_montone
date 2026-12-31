import FairBits

/-! A single fair layer is shared by all prescribed bias vectors.
One-sided approximation suffices, because association supplies the upper bound. -/
noncomputable section
namespace Tight.Fair
open Finset Sampling Compare
variable {I Ω : Type} [DecidableEq I] [Fintype Ω]

structure Layer (l : List I) (δ : ℝ) (μ : Ω → ℚ) (Z : Ω → Finset I) : Prop where
  nn : ∀ o, 0 ≤ μ o
  total : ∑ o, μ o = 1
  mean : ∀ i, marginal (fun o => (μ o:ℝ)) Z i = 1/2
  assoc : DetRound.Associated (fun o => (μ o:ℝ)) Z
  lower : ∀ f : Finset I → ℝ, Submodular f → (∀ U, 0 ≤ f U) →
    (1-δ)*draw l (fun _ => 1/2) f ≤ ∑ o, (μ o:ℝ)*f (Z o)

variable {l : List I} {δ : ℝ} {μ : Ω → ℚ} {Z : Ω → Finset I}

lemma Layer.total_real (h : Layer l δ μ Z) : ∑ o, (μ o:ℝ) = 1 := by exact_mod_cast h.total

lemma Layer.nn_real (h : Layer l δ μ Z) (o : Ω) : (0:ℝ) ≤ μ o := by exact_mod_cast h.nn o

lemma Layer.half (h : Layer l δ μ Z) (i : I) : (∑ o, (μ o:ℝ)*vertex (Z o) i) = 1/2 := by
  simpa only [vertex,mul_ite,mul_one,mul_zero,marginal] using h.mean i

lemma avg_sub {y : I → ℝ} (hy : ProbVec y)
    {G : Finset I → Finset I → ℝ} (h : ∀ T, Submodular (fun A => G A T)) :
    Submodular (fun A => draw l y (G A)) := by
  intro A B
  have he (f g : Finset I → ℝ) :
      draw l y f + draw l y g = draw l y (fun T => f T + g T) := by
    simpa only [one_mul] using (draw_linear (l := l) (z := y) (f := f) (g := g) 1 1).symm
  rw [he,he]
  exact draw_mono hy (fun T => h T A B)

lemma bias_next {N : ℕ} (k : ℕ) (x : ℝ) (t : Fin N) : bias (k+1) x t =
    if x ≤ 1/2 then bias k (remBias x) t/2 else (1+bias k (remBias x) t)/2 := by
  by_cases h : x ≤ 1/2 <;> simp only [bias,remBias,h,if_true,if_false]

variable [Fintype I]
lemma gate_value (x : I → ℝ) (A T : Finset I) (i : I) :
    vertex (gate x A T) i =
      if x i ≤ 1/2 then vertex A i * vertex T i
      else vertex A i + (1-vertex A i)*vertex T i := by
  by_cases hx : x i ≤ 1/2 <;> simp only [vertex,mem_gate,hx,if_true,if_false] <;>
    by_cases ha : i ∈ A <;> simp [ha]

end Tight.Fair
#print axioms Tight.Fair.avg_sub
