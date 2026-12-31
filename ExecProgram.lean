import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic

/-! A query program branches only after an oracle response or a coin.
The response type R is a parameter so that the same source can receive exact
oracle numbers. Ideal expectations use rational coins. -/
namespace Tight.Exec

structure Env (I R : Type) where
  test : Finset I → Bool
  value : Finset I → R

inductive Prog (I R α : Type) where
  | done (a : α)
  | check (U : Finset I) (k : Bool → Prog I R α)
  | read (U : Finset I) (k : R → Prog I R α)
  | toss (p : ℚ) (k : Bool → Prog I R α)

/-- Set one price to one and the others to zero to count a single kind of request. -/
structure Rate where
  test : ℕ
  value : ℕ
  coin : ℕ

namespace Prog
variable {I R α β : Type}

def bind (t : Prog I R α) (g : α → Prog I R β) : Prog I R β :=
  match t with
  | .done a => g a
  | .check U k => .check U (fun r => (k r).bind g)
  | .read U k => .read U (fun r => (k r).bind g)
  | .toss p k => .toss p (fun r => (k r).bind g)

variable (E : Env I R)

noncomputable def mean (t : Prog I R α) (f : α → ℝ) : ℝ :=
  match t with
  | .done a => f a
  | .check U k => (k (E.test U)).mean f
  | .read U k => (k (E.value U)).mean f
  | .toss p k => p * (k true).mean f + (1-(p:ℝ)) * (k false).mean f

/-- The postcondition and request budget are required on every path,
including outcomes of probability zero. -/
def Safe (w : Rate) (t : Prog I R α) (b : ℕ) (Q : α → Prop) : Prop :=
  match t with
  | .done a => Q a
  | .check U k => w.test ≤ b ∧ (k (E.test U)).Safe w (b-w.test) Q
  | .read U k => w.value ≤ b ∧ (k (E.value U)).Safe w (b-w.value) Q
  | .toss p k => 0 ≤ p ∧ p ≤ 1 ∧ w.coin ≤ b ∧ ∀ r, (k r).Safe w (b-w.coin) Q

variable {E} {w : Rate} {t : Prog I R α} {b c : ℕ} {Q Q' : α → Prop}

lemma mean_bind (E : Env I R) (t : Prog I R α) (g : α → Prog I R β) (f : β → ℝ) :
    (t.bind g).mean E f = t.mean E (fun a => (g a).mean E f) := by
  induction t <;> simp_all only [bind,mean]

lemma Safe.mono (h : t.Safe E w b Q) (hbc : b ≤ c) (hq : ∀ a, Q a → Q' a) :
    t.Safe E w c Q' := by
  induction t generalizing b c with
  | done a => exact hq a h
  | check U k ih =>
    rw [Safe] at h ⊢
    exact ⟨h.1.trans hbc,ih _ h.2 (Nat.sub_le_sub_right hbc _)⟩
  | read U k ih =>
    rw [Safe] at h ⊢
    exact ⟨h.1.trans hbc,ih _ h.2 (Nat.sub_le_sub_right hbc _)⟩
  | toss p k ih =>
    rw [Safe] at h ⊢
    exact ⟨h.1,h.2.1,h.2.2.1.trans hbc,fun r =>
      ih r (h.2.2.2 r) (Nat.sub_le_sub_right hbc _)⟩

lemma Safe.bind {g : α → Prog I R β} {S : β → Prop}
    (h : t.Safe E w b Q) (hg : ∀ a, Q a → (g a).Safe E w c S) :
    (t.bind g).Safe E w (b+c) S := by
  induction t generalizing b with
  | done a =>
    rw [Prog.bind]
    exact (hg a h).mono (Nat.le_add_left _ _) (fun _ => id)
  | check U k ih =>
    rw [Safe] at h
    rw [Prog.bind,Safe,show b+c-w.test = b-w.test+c from by omega]
    exact ⟨Nat.le_add_right_of_le h.1,ih _ h.2⟩
  | read U k ih =>
    rw [Safe] at h
    rw [Prog.bind,Safe,show b+c-w.value = b-w.value+c from by omega]
    exact ⟨Nat.le_add_right_of_le h.1,ih _ h.2⟩
  | toss p k ih =>
    rw [Safe] at h
    rw [Prog.bind,Safe,show b+c-w.coin = b-w.coin+c from by omega]
    exact ⟨h.1,h.2.1,Nat.le_add_right_of_le h.2.2.1,fun r => ih r (h.2.2.2 r)⟩

end Prog
end Tight.Exec
#print axioms Tight.Exec.Prog.Safe.bind
#print axioms Tight.Exec.Prog.mean_bind
