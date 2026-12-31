import DenseArmRows
import DetNodes

/-! A prefix price is a difference of two means divided by γ.
Both means lie in the same interval [0,B]. -/
namespace Tight.DenseArm
variable {I : Type} [DecidableEq I] {k : Finset I → ℝ} {B : ℝ}

lemma price_abs (hb : ∀ U, 0 ≤ k U ∧ k U ≤ B) (l : List I) (A : Finset I) (i : I) :
    |price k A l i| ≤ B := by
  induction l generalizing A with
  | nil => simpa [price] using (hb ∅).1.trans (hb ∅).2
  | cons j l ih =>
    rw [price]
    split
    · exact Sampling.payoff_difference hb _ _
    exact ih _

end Tight.DenseArm

namespace Tight.FiniteLP.Stage
open Finset Tight.Sampling Tight.LocalMoves Tight.DenseArm
variable {n : ℕ} {A : Type} [Fintype A] (s : Stage) (u : Point (Fin n))
  (c : Coupled s u A) (a : State (Fin n) (s.Color n))
  {f : Finset (Fin n) → ℝ} {B : ℝ}

lemma nodeEval_bound (hb : ∀ U, 0 ≤ f U ∧ f U ≤ B) (X : s.g.Diag) (v : Fin n → ℝ) :
    let y := s.armEval u a (s.colorProb X) f (fun j => (c.w j:ℝ)) c.Y v
    0 ≤ y ∧ y ≤ B := by
  have hw (j : A) : (0:ℝ) ≤ c.w j := by exact_mod_cast c.nonneg j
  refine ⟨sum_nonneg (fun j _ => mul_nonneg (hw j)
    (s.armTest_nonneg u a (fun U => (hb U).1) (by exact_mod_cast s.color_range X) _)),?_⟩
  have h (j : A) : s.armTest u a (s.colorProb X) f (c.Y v j) ≤ B := by
    apply le_trans (b := draw (s.colorList n) (fun _ => (s.colorProb X:ℝ)) (fun _ => B))
    · apply draw_mono (fun _ => s.color_range X)
      exact fun _ => (hb _).2
    rw [draw_const]
  refine (sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (h j) (hw j))).trans_eq ?_
  rw [← sum_mul,← Rat.cast_sum,c.total,Rat.cast_one,one_mul]

theorem nodePrice_abs_bound (hb : ∀ U, 0 ≤ f U ∧ f U ≤ B) (j : s.g.Dense) (i : Fin n) :
    |s.nodePrice u a f (fun o => (c.w o:ℝ)) c.Y j i| ≤ B / s.γ := by
  have hγ : (0:ℝ) < s.γ := by exact_mod_cast s.γ_pos
  rw [nodePrice,DenseArm.scaled,abs_div,abs_of_pos hγ]
  apply div_le_div_of_nonneg_right _ hγ.le
  exact price_abs (fun _ => s.nodeEval_bound u c a hb _ _) _ _ _

theorem nodePrice_abs (hn : ∀ U, 0 ≤ f U) (hb : ∀ U, f U ≤ n*B)
    (j : s.g.Dense) (i : Fin n) :
    |s.nodePrice u a f (fun o => (c.w o:ℝ)) c.Y j i| ≤ 2*n*B / s.γ := by
  refine (s.nodePrice_abs_bound u c a (fun U => ⟨hn U,hb U⟩) j i).trans ?_
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast s.γ_pos.le)
  linarith only [(hn ∅).trans (hb ∅)]

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.nodePrice_abs_bound
#print axioms Tight.FiniteLP.Stage.nodePrice_abs
