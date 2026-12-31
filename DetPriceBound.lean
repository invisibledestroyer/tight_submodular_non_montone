import DetRows
import LocalMovePi

namespace Tight.FiniteLP.Stage
open Finset Tight.LocalMoves Tight.Compare Tight.Sampling
variable {n : ℕ} {A : Type} [Fintype A] (s : Stage) (u : Point (Fin n))
    (d : DenseList s u A) (f : Finset (Fin n) → ℝ)
    (a : State (Fin n) (s.Color n)) {B : ℝ}

private lemma weighted_abs {p v : A → ℝ} (hp : ∀ j, 0 ≤ p j)
    (ht : ∑ j, p j = 1) (hv : ∀ j, |v j| ≤ B) :
    |∑ j, p j * v j| ≤ B := by
  apply (abs_sum_le_sum_abs _ _).trans
  have h (j : A) : |p j * v j| ≤ p j * B := by
    rw [abs_mul,abs_of_nonneg (hp j)]
    exact mul_le_mul_of_nonneg_left (hv j) (hp j)
  exact (sum_le_sum (s := univ) (fun j _ => h j)).trans_eq (by rw [← sum_mul,ht,one_mul])

lemma topWeight_total : ∑ j, (s.topWeight u d j:ℝ) = 1 := by
  simp only [Fintype.sum_prod_type,topWeight,Rat.cast_mul,← mul_sum,
    (s.mass_prob (n := n) s.g.topDiag).2,mul_one,← Rat.cast_sum,d.total,Rat.cast_one]

lemma q_abs : |(s.q:ℝ)| ≤ 1 := by
  rw [abs_of_nonneg (show (0:ℝ) ≤ s.q by exact_mod_cast s.q_range.1.le)]
  exact_mod_cast s.q_range.2.le

variable (hb : ∀ U, 0 ≤ f U ∧ f U ≤ B)
include hb

lemma mDet_abs (X : s.g.Diag) (i : Fin n) : |s.mDet u d f a X i| ≤ B := by
  apply weighted_abs (fun j => by exact_mod_cast d.nn X j)
    (by rw [← Rat.cast_sum,d.total,Rat.cast_one])
  intro j
  apply weighted_abs (s.mass_prob X).1 (s.mass_prob X).2
  intro O
  exact payoff_difference hb _ _

lemma piDet_abs (i : Fin n) : |s.piDet u d f a i| ≤ B := by
  unfold piDet gains kDet
  rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) s.q_abs).trans
  unfold topValue
  rw [← sum_sub_distrib]
  simp only [← mul_sub]
  exact weighted_abs (s.topWeight_nn u d) (s.topWeight_total u d)
    (fun _ => payoff_difference hb _ _)

lemma dsDet_abs (i : Fin n) :
    |s.dsDet u d f a i| ≤ (∑ X, s.g.weights.sparse X)*B := by
  unfold dsDet
  split
  · rw [abs_mul,sum_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) s.q_abs).trans
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro X _
    rw [abs_mul,abs_of_nonneg (s.g.weights.sparse_nn X)]
    exact mul_le_mul_of_nonneg_left (s.mDet_abs u d f a hb X i) (s.g.weights.sparse_nn X)
  rw [abs_zero]
  exact mul_nonneg (sum_nonneg fun X _ => s.g.weights.sparse_nn X) ((hb ∅).1.trans (hb ∅).2)

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.dsDet_abs
#print axioms Tight.FiniteLP.Stage.piDet_abs
