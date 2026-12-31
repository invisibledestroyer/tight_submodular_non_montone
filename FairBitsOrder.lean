import FairBits
import Mathlib.Data.Bool.Basic

namespace Tight.Fair
open Finset
variable {N : ℕ} {I : Type} [DecidableEq I] [Fintype I]

private lemma and_order : ∀ {a b c d : Bool}, a ≤ c → b ≤ d → (a && b) ≤ (c && d) :=
  by decide
private lemma or_order : ∀ {a b c d : Bool}, a ≤ c → b ≤ d → (a || b) ≤ (c || d) :=
  by decide

@[simp] theorem bit_zero (k : ℕ) (b : Fin k → Bool) (t : Fin N) : bit k 0 b t = false := by
  induction k with
  | zero =>
    have h : (0:ℝ) ≤ (t.val:ℝ)/N := by positivity
    simp [bit,not_lt.mpr h]
  | succ k ih => norm_num [bit,ih]

@[simp] theorem bit_one (k : ℕ) (b : Fin k → Bool) (t : Fin N) : bit k 1 b t = true := by
  induction k with
  | zero =>
    have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt t.isLt
    have h : (t.val:ℝ)/N < 1 := (div_lt_one hn).mpr (by exact_mod_cast t.isLt)
    simp [bit,h]
  | succ k ih => norm_num [bit,ih]

theorem bit_mono (k : ℕ) (b : Fin k → Bool) (t : Fin N) :
    Monotone fun x => bit k x b t := by
  induction k with
  | zero =>
    intro x y h
    simp only [bit,Bool.le_iff_imp,decide_eq_true_eq]
    exact fun hx => hx.trans_le h
  | succ k ih =>
    intro x y h
    simp only [bit]
    by_cases hy : y ≤ 1/2
    · rw [if_pos hy,if_pos (h.trans hy)]
      exact and_order le_rfl (ih _ (by linarith only [h]))
    rw [if_neg hy]
    split
    · exact (Bool.and_le_left _ _).trans (Bool.left_le_or _ _)
    exact or_order le_rfl (ih _ (by linarith only [h]))

theorem bit_mono_bits (k : ℕ) (x : ℝ) (t : Fin N) :
    Monotone fun b => bit k x b t := by
  induction k generalizing x with
  | zero => exact fun _ _ _ => le_rfl
  | succ k ih =>
    intro a b h
    simp only [bit]
    split
    · exact and_order (h 0) (ih _ (fun i => h i.succ))
    exact or_order (h 0) (ih _ (fun i => h i.succ))

theorem bit_antitone (k : ℕ) (x : ℝ) (b : Fin k → Bool) :
    Antitone (bit (N := N) k x b) := by
  induction k generalizing x with
  | zero =>
    intro i j hij
    simp only [bit,Bool.le_iff_imp,decide_eq_true_eq]
    exact fun h => lt_of_le_of_lt
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg _)) h
  | succ k ih =>
    intro i j hij
    rw [bit,bit]
    split
    · exact and_order le_rfl (ih _ _ hij)
    exact or_order le_rfl (ih _ _ hij)

theorem out_mono (k : ℕ) (B : Fin k → Finset I) (t : Fin N) :
    Monotone fun x => out k x B t := by
  intro x y h i hi
  rw [mem_out] at hi ⊢
  exact Bool.le_iff_imp.mp (bit_mono k _ t (h i)) hi

theorem out_mono_bits (k : ℕ) (x : I → ℝ) (t : Fin N) :
    Monotone fun B => out k x B t := by
  intro A B h i hi
  rw [mem_out] at hi ⊢
  refine Bool.le_iff_imp.mp (bit_mono_bits k (x i) t ?_) hi
  intro j
  simp only [Bool.le_iff_imp,decide_eq_true_eq]
  exact fun hj => h j hj

theorem out_antitone (k : ℕ) (x : I → ℝ) (B : Fin k → Finset I) :
    Antitone (out (N := N) k x B) := by
  intro i j h a ha
  rw [mem_out] at ha ⊢
  exact Bool.le_iff_imp.mp (bit_antitone k _ _ h) ha

@[simp] lemma out_zero (k : ℕ) (B : Fin k → Finset I) (t : Fin N) :
    out k (fun _ => 0) B t = ∅ := by ext; simp

@[simp] lemma out_one (k : ℕ) (B : Fin k → Finset I) (t : Fin N) :
    out k (fun _ => 1) B t = univ := by ext; simp

end Tight.Fair
#print axioms Tight.Fair.out_mono
#print axioms Tight.Fair.out_mono_bits
#print axioms Tight.Fair.out_antitone
#print axioms Tight.Fair.out_zero
#print axioms Tight.Fair.out_one
