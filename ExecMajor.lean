import ExecRandom
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace Tight.Exec
open Finset

/-- A worst-case bound by one fixed polynomial in the ground size. -/
def Major (f : ℕ → ℕ) := ∃ p : Polynomial ℕ, ∀ n, f n ≤ p.eval n

namespace Major
variable {f g : ℕ → ℕ}

lemma const (c : ℕ) : Major (fun _ => c) :=
  ⟨Polynomial.C c,by simp⟩

lemma size : Major (fun n => n) := ⟨Polynomial.X,by simp⟩

lemma le (hg : Major g) (h : ∀ n, f n ≤ g n) : Major f := by
  obtain ⟨p,hp⟩ := hg
  exact ⟨p,fun n => (h n).trans (hp n)⟩

lemma add (hf : Major f) (hg : Major g) : Major (fun n => f n + g n) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,fun n => by rw [Polynomial.eval_add]; exact Nat.add_le_add (hp n) (hq n)⟩

lemma mul (hf : Major f) (hg : Major g) : Major (fun n => f n * g n) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun n => by rw [Polynomial.eval_mul]; exact Nat.mul_le_mul (hp n) (hq n)⟩

lemma pow (hf : Major f) (k : ℕ) : Major (fun n => (f n)^k) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p^k,fun n => by rw [Polynomial.eval_pow]; exact Nat.pow_le_pow_left (hp n) _⟩

lemma sum {J : Type} [Fintype J] (g : J → ℕ → ℕ) (hg : ∀ j, Major (g j)) :
    Major (fun n => ∑ j, g j n) := by
  classical
  suffices ∀ s : Finset J, Major (fun n => ∑ j ∈ s, g j n) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert j s hj ih =>
    simp only [sum_insert hj]
    exact (hg j).add ih

lemma ceil (hf : Major f) (a : ℚ) : Major (fun n => ⌈a * f n⌉₊) := by
  apply ((const ⌈a⌉₊).mul hf).le
  intro n
  rw [Nat.ceil_le]
  simp only [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)

end Major
end Tight.Exec
#print axioms Tight.Exec.Major.ceil
#print axioms Tight.Exec.Major.sum
