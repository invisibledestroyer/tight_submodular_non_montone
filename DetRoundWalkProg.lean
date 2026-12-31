import DetRoundOracle

/-! A deterministic oracle program for a walk merging two layers, charged
for every independence test and both global endpoint evaluations. -/
namespace Tight.DetRound
open Exec Finset Packing
variable {I R Ω : Type} [DecidableEq I] [Fintype Ω] [Encodable Ω] [Field R]
    (le : R → R → Bool) (p : Ω → ℚ) (Z : Ω → Finset I)
    (test : Finset I → Bool) (cmp : Comparator I)
    (l : List I) (L : Mixture I) (a b : ℚ)

/-- All evaluated endpoints on the actual execution path have at most k
fractional marks. This is a predicate on the execution, not a branch in it. -/
def WalkCap (k : ℕ) : ℕ → Finset I → Finset I → Finset I → Prop
  | 0, _, _, _ => True
  | n+1, A, B, S =>
    if A = B then True else
    let (C,D) := proposal test l A B
    let T := mark S A B C D
    let X := (a,C)::(b,B)::L
    let Y := (a,A)::(b,D)::L
    (active T X).card ≤ k ∧ (active T Y).card ≤ k ∧
      if cmp T X Y then WalkCap k n A D T else WalkCap k n C B T

theorem walkCap_all [Fintype I] (n : ℕ) (A B S : Finset I) :
    WalkCap test cmp l L a b (Fintype.card I) n A B S := by
  induction n generalizing A B S with
  | zero => trivial
  | succ n ih =>
    rw [WalkCap]
    split
    · trivial
    dsimp only
    exact ⟨card_le_univ _,card_le_univ _,by split <;> apply ih⟩

def walkProg : ℕ → Finset I → Finset I → Finset I → Prog I R (Finset I × Finset I)
  | 0, A, _, S => .done (A,S)
  | n+1, A, B, S =>
    if A = B then .done (A,S) else
    (proposalProg l A B).bind fun ⟨C,D⟩ =>
      let T := mark S A B C D
      (compareProg le p Z l T ((a,C)::(b,B)::L) ((a,A)::(b,D)::L)).bind fun win =>
        if win then walkProg n A D T else walkProg n C B T

theorem walk_pure (n : ℕ) (A B S : Finset I) :
    (walkProg le p Z l L a b n A B S).Pure := by
  induction n generalizing A B S with
  | zero => trivial
  | succ n ih =>
    rw [walkProg]
    split
    · trivial
    apply (proposal_pure (R := R) l A B).bind
    rintro ⟨C,D⟩
    apply (compare_pure le p Z l _ _ _).bind
    intro win
    split <;> apply ih

def moveCost (n d k : ℕ) (w : Rate) : ℕ := proposalCost n w + compareCost d k w

theorem walk_safe (E : Env I R) (w : Rate) (hl : l.Nodup)
    {k n : ℕ} {A B S : Finset I}
    (hc : WalkCap E.test (compare le p Z l E.value) l L a b k n A B S) :
    (walkProg le p Z l L a b n A B S).Safe E w
      (n * moveCost l.length (Fintype.card Ω) k w)
      (· = walk E.test (compare le p Z l E.value) l L a b n A B S) := by
  induction n generalizing A B S with
  | zero => rfl
  | succ n ih =>
    rw [WalkCap] at hc
    rw [walkProg,walk]
    by_cases h : A = B
    · rw [if_pos h,if_pos h]
      rfl
    rw [if_neg h] at hc
    rw [if_neg h,if_neg h,Nat.succ_mul,Nat.add_comm,moveCost,add_assoc]
    apply (proposal_safe E w l A B).bind
    rintro _ rfl
    dsimp only at hc ⊢
    apply (compare_safe le p Z l _ _ _ E w hl hc.1 hc.2.1).bind
    rintro _ rfl
    have hnext := hc.2.2
    split
    · rename_i hwin
      rw [if_pos hwin] at hnext
      exact ih hnext
    rename_i hwin
    rw [if_neg hwin] at hnext
    exact ih hnext

end Tight.DetRound
#print axioms Tight.DetRound.walk_pure
#print axioms Tight.DetRound.walk_safe
