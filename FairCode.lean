import FairCodeGreedy

/-! Logarithmic length, fixed alphabet codes for the nonnegative embedding.
With h = floor(log₂(n+1))+1 we forbid h agreements among d*h positions. -/
namespace Tight.Fair
open Finset Tight.Exec

def codeCut (n : ℕ) := Nat.log 2 (n+1) + 1
def codeLen (d n : ℕ) := d * codeCut n
def codeAlphabet (d : ℕ) := 2^(d+1)

lemma codeAlphabet_pos (d : ℕ) : 0 < codeAlphabet d := by
  unfold codeAlphabet
  positivity

lemma codeLen_pos {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : 0 < codeLen d n :=
  Nat.mul_pos hd (Nat.succ_pos _)

lemma code_count {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    n * (2^(codeLen d n) * (codeAlphabet d)^(codeLen d n-codeCut n)) <
      (codeAlphabet d)^(codeLen d n) := by
  have hc : n < 2^(codeCut n) :=
    (Nat.lt_succ_self n).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1))
  have hc' : n*2^(codeLen d n) < (codeAlphabet d)^(codeCut n) := by
    rw [codeAlphabet,← pow_mul,Nat.succ_mul,pow_add,Nat.mul_comm n]
    exact Nat.mul_lt_mul_of_pos_left hc (by positivity)
  have hh : codeCut n ≤ codeLen d n := Nat.le_mul_of_pos_left _ hd
  rw [← Nat.mul_assoc]
  refine (Nat.mul_lt_mul_of_pos_right hc' (pow_pos (codeAlphabet_pos d) _)).trans_eq ?_
  rw [← pow_add,Nat.add_sub_of_le hh]

/-- The fallback symbol is never used by a successful scan. -/
def code (d n : ℕ) : Fin n → CodeWord (codeLen d n) (codeAlphabet d) :=
  greedyCode (codeCut n) (fun _ => ⟨0,codeAlphabet_pos d⟩) (List.finRange n)

theorem code_agreements {d n : ℕ} (hd : 1 ≤ d) {i j : Fin n} (hij : i ≠ j) :
    (matchSet (code d n i) (code d n j)).card < codeCut n :=
  greedyCode_spec (code_count hd n) _ _ i (List.mem_finRange i) j (List.mem_finRange j) hij

theorem code_overlap {d n : ℕ} {ρ : ℝ} (hd : 1 ≤ d) (hρ : 1 ≤ ρ * (d:ℝ))
    {i j : Fin n} (hij : i ≠ j) :
    ((matchSet (code d n i) (code d n j)).card:ℝ) ≤ ρ * codeLen d n := by
  refine (Nat.cast_le.mpr (code_agreements hd hij).le).trans ?_
  rw [codeLen,Nat.cast_mul,← mul_assoc]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) hρ

theorem major_codeLen (d b : ℕ) : Major (fun n => b ^ codeLen d n) := by
  have hc : Major (fun n => 2 ^ codeCut n) := by
    apply (((Major.size.add (Major.const 1)).add (Major.const 1)).mul (Major.const 2)).le
    intro n
    rw [codeCut,pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_add_one _ _)
  let p := Nat.log 2 b + 1
  have hp : b ≤ 2^p := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) b).le
  apply (hc.pow (p*d)).le
  intro n
  refine (Nat.pow_le_pow_left hp (codeLen d n)).trans_eq ?_
  rw [← pow_mul,← pow_mul,codeLen]
  congr 1
  ring

theorem major_codeWords (d : ℕ) :
    Major (fun n => (codeWords (codeAlphabet d) (codeLen d n)).length) := by
  simp only [length_codeWords]
  exact major_codeLen d _

theorem exists_code {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ d : ℕ, 1 ≤ d ∧ (∀ b : ℕ, Major (fun n => b ^ codeLen d n)) ∧
      ∀ (n : ℕ) (i j : Fin n), i ≠ j →
        ((matchSet (code d n i) (code d n j)).card:ℝ) ≤ ρ * codeLen d n := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ρ)
  have hp : 0 < d := by exact_mod_cast (div_pos one_pos hρ).trans hd
  have hmul : 1 ≤ ρ * (d:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hρ).mp hd.le
  exact ⟨d,hp,major_codeLen d,fun _ _ _ h => code_overlap hp hmul h⟩

end Tight.Fair
#print axioms Tight.Fair.code_overlap
#print axioms Tight.Fair.major_codeLen
#print axioms Tight.Fair.major_codeWords
#print axioms Tight.Fair.exists_code
