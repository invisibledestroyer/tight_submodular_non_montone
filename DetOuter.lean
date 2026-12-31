import LocalMoveProg
import ExecProfile
import ExecMajor

/-! Deterministic outer driver. A single call returns both the candidate
and its direction. The projection and all comparisons are oracle programs.
The scale allows the bound D n² B₀ on each direction coordinate. -/
namespace Tight.Exec
open Tight.FiniteLP Tight.Packing Tight.Sampling Tight.Greedy Tight.Outer

variable {I R α : Type}

theorem Prog.Pure.fair {p : Prog I R α} (h : p.Pure) : p.Fair := by
  induction p with
  | done => exact True.intro
  | read _ _ ih | check _ _ ih => exact fun x => ih x (h x)
  | toss => contradiction

theorem Prog.Pure.mask [DecidableEq I] {p : Prog I R α} (h : p.Pure) (S : Finset I) :
    (p.masked S).Pure := by
  induction p with
  | done => exact True.intro
  | read _ _ ih | check _ _ ih => exact fun x => ih x (h x)
  | toss => contradiction

section Pure
variable [DecidableEq I] (cmp : R → R → Bool)

lemma pure_detect (l : List I) : (detect l : Prog I R _).Pure := by
  induction l with
  | nil => exact True.intro
  | cons i l ih =>
    rw [detect,Prog.Pure]
    exact fun b => ih.bind fun _ => True.intro

lemma pure_base (l : List I) : (baseRead cmp l).Pure := by
  induction l with
  | nil => exact fun _ => True.intro
  | cons i l ih =>
    rw [baseRead,Prog.Pure]
    exact fun b => ih.bind fun _ => True.intro

lemma pure_scan (l : List I) (A : Finset I) : (scanTests A l : Prog I R _).Pure := by
  induction l generalizing A with
  | nil => exact True.intro
  | cons i l ih =>
    rw [scanTests,Prog.Pure]
    exact fun b => ih _

end Pure

namespace DetOuter

abbrev Reply (R : Type) (n : ℕ) := Greedy.Sub n × (Fin n → R)
abbrev CompareCode (R : Type) (n : ℕ) :=
  Point (Fin n) → R → Prog (Fin n) R (Reply R n)
abbrev Code (R : Type) := ∀ n, CompareCode R n

structure Limits where
  scale : ℚ
  charge : Rate → ℕ → ℕ

def ticks (d : Limits) (η : ℚ) (n : ℕ) : ℕ :=
  ⌈4*d.scale/η*(n:ℚ)^3⌉₊

def stepCost (b : ℕ) (w : Rate) (n s : ℕ) :=
  b + ((4*s^2)*(n*w.test) + (w.value+w.value))

def cost (d : Limits) (η : ℚ) (w : Rate) (n : ℕ) :=
  n*w.test + ((n+1)*w.value +
    (ticks d η n)^2 * stepCost (d.charge w n) w n (ticks d η n))

theorem major_cost {d : Limits} (η : ℚ) (w : Rate) (hc : Major (d.charge w)) :
    Major (cost d η w) := by
  have hs : Major (ticks d η) := ((Major.size.pow 3).ceil (4*d.scale/η)).le
    (by intro n; simp [ticks])
  have ht := Major.size.mul (Major.const w.test)
  have hu := (Major.size.add (Major.const 1)).mul (Major.const w.value)
  have hp := ((Major.const 4).mul (hs.pow 2)).mul ht
  exact ht.add (hu.add ((hs.pow 2).mul
    (hc.add (hp.add (Major.const (w.value+w.value))))))

section Source
variable [Field R] {n : ℕ} (cmp : R → R → Bool)
    (call : CompareCode R n) (s : ℕ) (K B : R)

def play : ℕ → Mixture (Fin n) → Prog (Fin n) R (Greedy.Sub n)
  | 0, _ => .done ∅
  | k+1, L =>
    (call (point L) B).bind fun reply =>
      (projectRun cmp (List.finRange n) s L (fun i => reply.2 i / K)).bind fun L' =>
        (play k L').bind fun A => better cmp reply.1 A

def size (d : Limits) (n : ℕ) (B : R) := (d.scale:R)*(n:R)^2*B

def body (d : Limits) (η : ℚ) :=
  (baseRead cmp (List.finRange n)).bind fun x =>
    if cmp x 0 then .done ∅ else
    play cmp call (ticks d η n) (size d n x) x ((ticks d η n)^2) (startMix n)

def run (d : Limits) (η : ℚ) : Prog (Fin n) R (Greedy.Sub n) :=
  if n = 0 then .done ∅ else
  (detect (List.finRange n)).bind fun S => (body cmp call d η).masked S

lemma pure_improve (l : List (Fin n)) (z : Fin n → R) (t : ℚ) (k : ℕ)
    (L : Mixture (Fin n)) : (improve cmp l z t k L).Pure := by
  induction k generalizing L with
  | zero => exact True.intro
  | succ k ih =>
    rw [improve]
    apply (pure_scan _ _).bind
    intro A
    split
    · exact True.intro
    exact ih _

variable {call} (h : ∀ u x, (call u x).Pure)
include h

lemma play_pure (k : ℕ) (L : Mixture (Fin n)) : (play cmp call s K B k L).Pure := by
  induction k generalizing L with
  | zero => exact True.intro
  | succ k ih =>
    rw [play]
    apply (h _ _).bind
    intro r
    apply (pure_improve cmp _ _ _ _ _).bind
    intro U
    exact (ih U).bind fun _ _ _ => True.intro

theorem run_pure (d : Limits) (η : ℚ) : (run cmp call d η).Pure := by
  rw [run]
  split
  · exact True.intro
  apply (pure_detect _).bind
  intro S
  apply Prog.Pure.mask
  apply (pure_base cmp _).bind
  intro x
  split
  · exact True.intro
  exact play_pure cmp _ _ _ h _ _

end Source
end DetOuter
end Tight.Exec
#print axioms Tight.Exec.DetOuter.major_cost
#print axioms Tight.Exec.DetOuter.run_pure
