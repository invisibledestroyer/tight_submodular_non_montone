import FairCode
import Mathlib.Data.Real.Sqrt

/-! One nonzero entry in each block, normalized by the square root
of the number of blocks. The integer code determines all locations. -/
noncomputable section
namespace Tight.Fair
open Finset Tight.Exec
variable {r m d n : ℕ}

def oneHot (x : CodeWord r m) (p : Fin r × Fin m) : ℝ :=
  if x p.1 = p.2 then 1 else 0

def wordVec (x : CodeWord r m) (p : Fin r × Fin m) : ℝ :=
  oneHot x p / Real.sqrt r

lemma wordVec_nonneg (x : CodeWord r m) (p : Fin r × Fin m) : 0 ≤ wordVec x p := by
  unfold wordVec oneHot
  split <;> positivity

lemma oneHot_dot (x y : CodeWord r m) :
    (∑ p, oneHot x p * oneHot y p) = ((matchSet x y).card:ℝ) := by
  simp only [Fintype.sum_prod_type,oneHot,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  simp [matchSet,← sum_filter,eq_comm]

lemma wordVec_dot (x y : CodeWord r m) :
    (∑ p, wordVec x p * wordVec y p) = ((matchSet x y).card:ℝ) / r := by
  simp only [wordVec,div_mul_div_comm,← sum_div,← pow_two,Real.sq_sqrt (Nat.cast_nonneg _),
    oneHot_dot]

lemma wordVec_unit (hr : 0 < r) (x : CodeWord r m) :
    (∑ p, wordVec x p * wordVec x p) = 1 := by
  rw [wordVec_dot]
  simp [matchSet,show (r:ℝ) ≠ 0 by positivity]

lemma wordVec_apply (x : CodeWord r m) (z : Fin r × Fin m → ℝ) :
    (∑ p, wordVec x p * z p) = (∑ j, z (j,x j)) / Real.sqrt r := by
  simp only [wordVec,div_mul_eq_mul_div,← sum_div,Fintype.sum_prod_type,oneHot,ite_mul,
    one_mul,zero_mul,sum_ite_eq,mem_univ,if_true]

abbrev CodeAxis (d n : ℕ) := Fin (codeLen d n) × Fin (codeAlphabet d)

def codeVec (d n : ℕ) (i : Fin n) : CodeAxis d n → ℝ := wordVec (code d n i)

lemma codeVec_nonneg (d n : ℕ) (i : Fin n) (p : CodeAxis d n) : 0 ≤ codeVec d n i p :=
  wordVec_nonneg _ _

lemma codeVec_unit (hd : 1 ≤ d) (i : Fin n) :
    (∑ p, codeVec d n i p * codeVec d n i p) = 1 :=
  wordVec_unit (codeLen_pos hd n) _

lemma codeVec_dot {ρ : ℝ} (hd : 1 ≤ d)
    (h : ∀ i j : Fin n, i ≠ j →
      ((matchSet (code d n i) (code d n j)).card:ℝ) ≤ ρ * codeLen d n)
    {i j : Fin n} (hij : i ≠ j) :
    (∑ p, codeVec d n i p * codeVec d n j p) ≤ ρ := by
  unfold codeVec
  rw [wordVec_dot,div_le_iff₀ (show (0:ℝ) < codeLen d n by exact_mod_cast codeLen_pos hd n)]
  exact h i j hij

lemma major_codeAxis (d b : ℕ) : Major (fun n => b ^ Fintype.card (CodeAxis d n)) := by
  simpa only [CodeAxis,Fintype.card_prod,Fintype.card_fin,← pow_mul,Nat.mul_comm (codeAlphabet d)]
    using major_codeLen d (b ^ codeAlphabet d)

theorem exists_codeVec {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ d : ℕ, 1 ≤ d ∧ (∀ b, Major (fun n => b ^ Fintype.card (CodeAxis d n))) ∧
      (∀ n (i : Fin n) p, 0 ≤ codeVec d n i p) ∧
      (∀ n (i : Fin n), (∑ p, codeVec d n i p * codeVec d n i p) = 1) ∧
      ∀ n (i j : Fin n), i ≠ j → (∑ p, codeVec d n i p * codeVec d n j p) ≤ ρ := by
  obtain ⟨d,hd,_,hc⟩ := exists_code hρ
  exact ⟨d,hd,major_codeAxis d,codeVec_nonneg d,fun _ => codeVec_unit hd,
    fun n _ _ hij => codeVec_dot hd (hc n) hij⟩

end Tight.Fair
#print axioms Tight.Fair.wordVec_apply
#print axioms Tight.Fair.exists_codeVec
