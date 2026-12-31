import FairRobust
import Mathlib.Algebra.Order.Floor.Ring

/-! A single denominator suffices for one finite fair layer. Equal
input weights remain equal, which preserves the complement pairing. -/
noncomputable section
namespace Tight.Fair
open Finset
variable {Ω : Type} [Fintype Ω] {x β : ℝ} {N : ℕ} {p : Ω → ℝ}

def floorGrid (N : ℕ) (x : ℝ) : ℚ := (⌊x*N⌋₊:ℚ)/N

lemma floorGrid_nn (N : ℕ) (x : ℝ) : 0 ≤ floorGrid N x := by
  unfold floorGrid
  positivity

lemma floorGrid_cast (N : ℕ) (x : ℝ) :
    (floorGrid N x:ℝ) = (⌊x*N⌋₊:ℝ)/N := by simp [floorGrid]

lemma floorGrid_le (hN : 0 < N) (hx : 0 ≤ x) : (floorGrid N x:ℝ) ≤ x := by
  rw [floorGrid_cast,div_le_iff₀ (by exact_mod_cast hN : (0:ℝ) < N)]
  exact Nat.floor_le (by positivity)

lemma floorGrid_err (hN : 0 < N) (x : ℝ) : x - (floorGrid N x:ℝ) ≤ 1/N := by
  rw [floorGrid_cast,sub_le_iff_le_add,← add_div,
    le_div_iff₀ (by exact_mod_cast hN : (0:ℝ) < N)]
  exact (Nat.lt_floor_add_one (x*N)).le.trans_eq (add_comm _ _)

lemma floorGrid_sum (hN : 0 < N) (x : Ω → ℝ) :
    ∑ o, (x o - (floorGrid N (x o):ℝ)) ≤ (Fintype.card Ω:ℝ)/N := by
  refine (sum_le_sum (s := univ) (fun o _ => floorGrid_err hN (x o))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one]

theorem paired_weights (hp : ∀ o, 0 ≤ p o) (e : Ω ≃ Ω) (he : ∀ o, p (e o) = p o)
    (hb : 0 < β) (hb' : β < 1) :
    ∃ q : Ω → ℚ, (∀ o, q (e o) = q o) ∧ (∀ o, 0 ≤ q o) ∧
      (∀ o, (q o:ℝ) ≤ (1-β)*p o) ∧ (∑ o, ((1-β)*p o - (q o:ℝ))) ≤ β^2/16 := by
  have hε : 0 < β^2/16 := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((Fintype.card Ω:ℝ)/(β^2/16))
  have hn : (0:ℝ) < N := (div_nonneg (Nat.cast_nonneg _) hε.le).trans_lt hN
  have hn' : 0 < N := by exact_mod_cast hn
  refine ⟨fun o => floorGrid N ((1-β)*p o),fun o => by simp only [he],
    fun _ => floorGrid_nn _ _,fun o => floorGrid_le hn'
      (mul_nonneg (sub_nonneg.mpr hb'.le) (hp o)),?_⟩
  apply (floorGrid_sum hn' (fun o => (1-β)*p o)).trans
  rw [div_le_iff₀ hn,mul_comm]
  exact (div_le_iff₀ hε).mp hN.le

end Tight.Fair
#print axioms Tight.Fair.paired_weights
