import FairLevels

namespace Tight.Fair
open Finset
variable {N : ℕ} {I : Type} [DecidableEq I] [Fintype I]

noncomputable def bit : (k : ℕ) → ℝ → (Fin k → Bool) → Fin N → Bool
  | 0, x, _, t => decide ((t.val:ℝ)/N < x)
  | k+1, x, b, t =>
    if x ≤ 1/2 then b 0 && bit k (2*x) (fun j => b j.succ) t
    else b 0 || bit k (2*x-1) (fun j => b j.succ) t

noncomputable def out (k : ℕ) (x : I → ℝ) (B : Fin k → Finset I) (t : Fin N) :=
  univ.filter (fun i => bit k (x i) (fun j => decide (i ∈ B j)) t)

@[simp] lemma mem_out (k : ℕ) (x : I → ℝ) (B : Fin k → Finset I) (t : Fin N) (i : I) :
    i ∈ out k x B t ↔ bit k (x i) (fun j => decide (i ∈ B j)) t = true := by
  simp [out]

noncomputable def remBias (x : ℝ) := if x ≤ 1/2 then 2*x else 2*x-1

noncomputable def gate (x : I → ℝ) (A T : Finset I) : Finset I :=
  univ.filter fun i => if x i ≤ 1/2 then i ∈ A ∧ i ∈ T else i ∈ A ∨ i ∈ T

@[simp] lemma mem_gate (x : I → ℝ) (A T : Finset I) (i : I) :
    i ∈ gate x A T ↔ if x i ≤ 1/2 then i ∈ A ∧ i ∈ T else i ∈ A ∨ i ∈ T := by
  simp [gate]

lemma out_succ (k : ℕ) (x : I → ℝ) (B : Fin (k+1) → Finset I) (t : Fin N) :
    out (k+1) x B t =
      gate x (B 0) (out k (fun i => remBias (x i)) (fun j => B j.succ) t) := by
  ext i
  by_cases hi : x i ≤ 1/2 <;> simp [bit,remBias,hi,-one_div]

lemma out_base (x : I → ℝ) (B : Fin 0 → Finset I) (t : Fin N) :
    out 0 x B t = univ.filter fun i => (t.val:ℝ)/N < x i := by
  ext i
  simp [bit]

end Tight.Fair
#print axioms Tight.Fair.out_succ
