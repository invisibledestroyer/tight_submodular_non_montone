import DetRoundEval
import LocalMoveProg
import ExecMajor

/-! Exact query programs for a global endpoint. The cost depends on the
number of currently fractional marks, excluding all fixed coordinates. -/
namespace Tight.DetRound
open Exec Finset Packing
variable {I R Ω : Type} [DecidableEq I] [Field R]

def query (q : I → ℚ) : List I → (Finset I → Prog I R R) → Prog I R R
  | [], g => g ∅
  | i :: l, g =>
    if q i = 0 then query q l g
    else if q i = 1 then query q l (fun A => g (insert i A))
    else (query q l g).bind fun x =>
      (query q l (fun A => g (insert i A))).bind fun y =>
        .done ((1-(q i:R))*x + (q i:R)*y)

def branching (q : I → ℚ) (l : List I) : ℕ :=
  (l.toFinset.filter (fun i => q i ≠ 0 ∧ q i ≠ 1)).card

def active (S : Finset I) (L : Mixture I) : Finset I :=
  S.filter fun i => coord L i ≠ 0 ∧ coord L i ≠ 1

theorem branching_le (S A : Finset I) (L : Mixture I) (l : List I) :
    branching (patchQ A S L) l ≤ (active S L).card := by
  apply card_le_card
  intro i hi
  obtain ⟨-,h₀,h₁⟩ := mem_filter.mp hi
  by_cases h : i ∈ S
  · refine mem_filter.mpr ⟨h,?_⟩
    simpa [patchQ,h] using And.intro h₀ h₁
  by_cases hi : i ∈ A
  · exact (h₁ (by simp [patchQ,h,hi])).elim
  exact (h₀ (by simp [patchQ,h,hi])).elim

theorem query_pure (q : I → ℚ) (l : List I) {g : Finset I → Prog I R R}
    (h : ∀ A, (g A).Pure) : (query q l g).Pure := by
  induction l generalizing g with
  | nil => exact h ∅
  | cons i l ih =>
    rw [query]
    split
    · exact ih h
    split
    · exact ih (fun _ => h _)
    exact (ih h).bind fun _ => (ih (g := fun A => g (insert i A)) (fun _ => h _)).bind
      fun _ => True.intro

theorem query_safe (E : Env I R) (w : Rate) (q : I → ℚ) {l : List I} (hl : l.Nodup)
    {g : Finset I → Prog I R R} {f : Finset I → R}
    (h : ∀ A, (g A).Safe E w w.value (· = f A)) :
    (query q l g).Safe E w (2^branching q l * w.value) (· = enumerate q l f) := by
  induction l generalizing g f with
  | nil => simpa [branching,query,enumerate] using h ∅
  | cons i l ih =>
    obtain ⟨hne,hl⟩ := List.nodup_cons.mp hl
    have hi : i ∉ l.toFinset.filter (fun j => q j ≠ 0 ∧ q j ≠ 1) := by simp [hne]
    have he : branching q (i::l) = if q i ≠ 0 ∧ q i ≠ 1 then branching q l + 1 else
        branching q l := by
      unfold branching
      rw [List.toFinset_cons,filter_insert]
      split
      · exact card_insert_of_notMem hi
      rfl
    have hx := ih hl h
    have hy := ih hl (g := fun A => g (insert i A)) (f := fun A => f (insert i A))
      (fun _ => h _)
    rw [query,enumerate,he]
    by_cases h₀ : q i = 0
    · simpa only [h₀,ne_eq,not_true_eq_false,false_and,↓reduceIte] using hx
    by_cases h₁ : q i = 1
    · simpa only [h₁,ne_eq,not_true_eq_false,and_false,one_ne_zero,↓reduceIte] using hy
    simp only [if_neg h₀,if_neg h₁,if_pos (And.intro h₀ h₁)]
    rw [pow_succ,mul_two,add_mul]
    apply hx.bind
    rintro _ rfl
    exact hy.bind (c := 0) (by rintro _ rfl; rfl)

variable [Fintype Ω] [Encodable Ω] (p : Ω → ℚ) (Z : Ω → Finset I)
    (l : List I) (S : Finset I) (L : Mixture I)

def endpointProg : Prog I R R :=
  Prog.sumAll fun o =>
    (query (patchQ (Z o) S L) l (fun A => .read A .done)).bind
      fun x => .done ((p o:R)*x)

theorem endpoint_pure : (endpointProg p Z l S L : Prog I R R).Pure :=
  Prog.Pure.sumAll fun o => (query_pure (patchQ (Z o) S L) l (R := R)
    (g := fun A => .read A .done) (fun _ _ => True.intro)).bind
    fun _ => True.intro

theorem endpoint_safe (E : Env I R) (w : Rate) (hl : l.Nodup) :
    (endpointProg p Z l S L).Safe E w
      (Fintype.card Ω * (2^(active S L).card * w.value)) (· = evaluate p Z l E.value S L) := by
  apply Prog.safe_exact_sum
  intro o
  have h := query_safe E w (patchQ (Z o) S L) hl
    (g := fun A => .read A .done) (f := E.value) (fun _ => ⟨le_rfl,rfl⟩)
  have hm := h.mono (Nat.mul_le_mul_right w.value
    (Nat.pow_le_pow_right (by decide : 0 < 2) (branching_le S (Z o) L l))) (fun _ => id)
  exact hm.bind (c := 0) (by rintro _ rfl; rfl)

open Exec.Major

theorem major_endpoint {D k : ℕ → ℕ} (hD : Major D) (c : ℕ)
    (hk : ∀ n, k n ≤ 2 + 2 * (Nat.log 2 (2*n) + c)) :
    Major (fun n => D n * 2 ^ k n) := by
  apply hD.mul
  apply ((const (2^2)).mul ((((const 2).mul size).add (const 1)).mul (const (2^c)) |>.pow 2)).le
  intro n
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) (hk n)).trans
  rw [pow_add,Nat.mul_comm 2 (Nat.log 2 (2*n) + c),pow_mul,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (Nat.pow_log_le_add_one _ _)) _)

end Tight.DetRound
#print axioms Tight.DetRound.endpoint_pure
#print axioms Tight.DetRound.endpoint_safe
#print axioms Tight.DetRound.major_endpoint
