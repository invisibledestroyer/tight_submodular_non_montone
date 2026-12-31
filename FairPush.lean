import FairLayer

/-! Grouping all outcomes with the same encoding preserves every test
expectation, including association and exact marginals. -/
noncomputable section
namespace Tight.Fair
open Finset Sampling Compare
variable {I Ω B : Type} [DecidableEq I] [Fintype Ω] [Fintype B]
    {l : List I} {δ : ℝ} {μ : Ω → ℚ} {Z : Ω → Finset I}

def packed (μ : Ω → ℚ) (e : Ω → B) (b : B) : ℚ := by
  classical
  exact ∑ o, if e o = b then μ o else 0

lemma packed_total (e : Ω → B) : ∑ b, packed μ e b = ∑ o, μ o := by
  classical
  unfold packed
  rw [sum_comm]
  simp

lemma packed_eval (e : Ω → B) (f : B → ℝ) :
    ∑ b, (packed μ e b:ℝ) * f b = ∑ o, (μ o:ℝ) * f (e o) := by
  classical
  simp only [packed,Rat.cast_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_eq_single (e o)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem Layer.compress (h : Layer l δ μ Z) (e : Ω → B) (Y : B → Finset I)
    (he : ∀ o, Y (e o) = Z o) : Layer l δ (packed μ e) Y where
  nn := fun _ => sum_nonneg fun o _ => by split; exact h.nn o; exact le_rfl
  total := (packed_total e).trans h.total
  mean i := by
    have g := packed_eval (μ := μ) e (fun b => vertex (Y b) i)
    simp only [he] at g
    simpa only [marginal,vertex,mul_ite,mul_one,mul_zero] using g.trans (h.half i)
  assoc := by
    intro a b ha hb
    rw [packed_eval e (fun w => a (Y w)*b (Y w)),packed_eval e (fun w => a (Y w)),
        packed_eval e (fun w => b (Y w))]
    simp only [he]
    exact h.assoc a b ha hb
  lower := by
    intro f hf hn
    rw [packed_eval e (fun w => f (Y w))]
    simp only [he]
    exact h.lower f hf hn

end Tight.Fair
#print axioms Tight.Fair.Layer.compress
