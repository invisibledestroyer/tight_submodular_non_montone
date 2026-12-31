import LocalMoveProg
import LocalMoveStage
import SearchSum

namespace Tight.LocalMoves
open Tight.Exec Tight.SearchBound
variable {I C Ω R : Type}

def Table.law (p : Table I C Ω) : Law I C Ω :=
  ⟨fun o => p.μ o,fun o => p.r o,p.dense,p.colors⟩

variable [DecidableEq I] [DecidableEq C] [Fintype Ω] [Encodable Ω]

theorem Table.evaluate_safe (p : Table I C Ω) (s : State I C) (E : Env I ℝ) (w : Rate) :
    (p.evaluate s).Safe E w (Fintype.card Ω*w.value) (· = p.law.Φ E.value s) := by
  simpa only [Law.Φ,Law.Z,avg,law,LocalBound.sample,query,Rat.smul_def]
    using p.evaluate_exact s E w

section Query
variable [Sub R] (test : Finset I → Prog I R Bool) (Φ : State I C → Prog I R R)
    (le : R → R → Bool) (ℓ : R)

def queryMove (s : State I C) (m : Move I C) : Prog I R Bool :=
  (test (after s m).W).bind fun ok =>
    if fresh s m && ok then
      (Φ (after s m)).bind fun x => (Φ s).bind fun y => .done (!le (x-y) ℓ)
    else .done false

variable [Fintype I] [Fintype C] [Encodable I] [Encodable C]

def queryWalk : ℕ → State I C → Prog I R (State I C)
  | 0,s => .done s
  | fuel+1,s =>
      (Prog.first (queryMove test Φ le ℓ s) (moves I C)).bind fun r =>
        match r with
        | none => .done s
        | some m => queryWalk fuel (after s m)

variable {test Φ}

omit [DecidableEq C] in
theorem queryWalk_pure (ht : ∀ A, (test A).Pure) (hΦ : ∀ s, (Φ s).Pure)
    (fuel : ℕ) (s : State I C) : (queryWalk test Φ le ℓ fuel s).Pure := by
  induction fuel generalizing s with
  | zero => exact True.intro
  | succ k ih =>
    rw [queryWalk]
    apply Prog.Pure.bind
    · apply Prog.Pure.first
      intro m
      rw [queryMove]
      apply (ht _).bind
      intro b
      split
      · exact (hΦ _).bind fun _ => (hΦ _).bind fun _ => True.intro
      exact True.intro
    intro m
    cases m with
    | none => exact True.intro
    | some m => exact ih _

variable {E : Env I R} {w : Rate} {b c : ℕ}
    {t : Finset I → Bool} {f : State I C → R}
    (ht : ∀ A, (test A).Safe E w b (· = t A))
    (hΦ : ∀ s, (Φ s).Safe E w c (· = f s))
include ht hΦ

omit [Fintype I] [Fintype C] [Encodable I] [Encodable C] [DecidableEq C] in
lemma queryMove_safe (s : State I C) (m : Move I C) :
    (queryMove test Φ le ℓ s m).Safe E w (b+(c+c)) (· = accept t f le ℓ s m) := by
  rw [queryMove,accept]
  apply (ht _).bind
  rintro _ rfl
  cases h : fresh s m && t (after s m).W with
  | false => rfl
  | true =>
    apply (hΦ _).bind
    rintro _ rfl
    apply (hΦ _).bind (c := 0)
    rintro _ rfl
    rfl

omit [DecidableEq C] in
theorem queryWalk_safe (fuel : ℕ) (s : State I C) :
    (queryWalk test Φ le ℓ fuel s).Safe E w
      (fuel*((moves I C).length*(b+(c+c)))) (· = walk t f le ℓ fuel s) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [queryWalk,walk,Nat.succ_mul,Nat.add_comm]
    apply (Prog.safe_first (queryMove_safe le ℓ ht hΦ s) (moves I C)).bind
    rintro _ rfl
    cases (moves I C).find? (accept t f le ℓ s) with
    | none => rfl
    | some m => exact ih _

end Query
end Tight.LocalMoves

#print axioms Tight.LocalMoves.Table.evaluate_safe
#print axioms Tight.LocalMoves.queryWalk_safe
#print axioms Tight.LocalMoves.queryWalk_pure
