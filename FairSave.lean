import FairClip
import FairBall
import ExecMajor

/-! The two exceptional outputs are stored just once, even if many
different inputs or both tail events lead to the same set. -/
namespace Tight.Fair
open Finset Exec
variable {I J T : Type} [DecidableEq I] [Fintype I] [Fintype J]

abbrev Small (J T : Type) [Fintype J] (L : ℕ) := (ball J (2*L) × T) ⊕ Bool

lemma inner_small {L : ℕ} {y : J → ℤ} (hp : ¬tailEvent L y) (hn : ¬tailEvent L (-y)) :
    ∑ j, (y j).natAbs ≤ 2*L * Fintype.card J := by
  have he (j : J) : (y j).natAbs = (y j).toNat + ((-y) j).toNat := by
    simp only [Pi.neg_apply]
    omega
  unfold tailEvent at hp hn
  simp only [he,sum_add_distrib]
  rw [mul_assoc,two_mul]
  exact Nat.add_le_add (le_of_not_gt hp) (le_of_not_gt hn)

variable (L : ℕ) (A : (J → ℤ) → T → Finset I)

def save (v : (J → ℤ) × T × Bool) : Small J T L :=
  if h : tailEvent L v.1 ∨ tailEvent L (-v.1) then
    .inr (decide (clip L A v = univ))
  else .inl (⟨v.1,inner_small (not_or.mp h).1 (not_or.mp h).2⟩,v.2.1)

def restore : Small J T L → Finset I
  | .inl s => A s.1.val s.2
  | .inr b => if b then univ else ∅

lemma restore_save (v : (J → ℤ) × T × Bool) : restore L A (save L A v) = clip L A v := by
  unfold save
  split
  · rename_i h
    simp only [restore,decide_eq_true_eq]
    split
    · exact Eq.symm (by assumption)
    · rename_i hn
      exact ((clip_outer L A v h).resolve_right hn).symm
  · rename_i h
    exact (clip_inner L A v (not_or.mp h).1 (not_or.mp h).2).symm

theorem small_major {J T : ℕ → Type} [∀ n, Fintype (J n)] [∀ n, Fintype (T n)]
    (hj : ∀ b : ℕ, Major (fun n => b ^ Fintype.card (J n)))
    (ht : Major (fun n => Fintype.card (T n))) :
    Major (fun n => Fintype.card (Small (J n) (T n) L)) := by
  simp only [Small,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  exact (((hj (3*2^(2*L))).le (fun n => ball_bound (2*L) (J n))).mul ht).add (Major.const 2)

end Tight.Fair
#print axioms Tight.Fair.restore_save
#print axioms Tight.Fair.small_major
