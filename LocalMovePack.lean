import LocalMoveCache
import LocalMoveStage

namespace Tight.Packing.Oracle
open Finset Tight.Exec

variable {I J G R : Type} [DecidableEq I] [DecidableEq J] [DecidableEq G]
    [Fintype I] [Encodable I] [Fintype J] [Encodable J]
    (π : I → G) (l : List (I × J)) (X : Finset I)

abbrev Result (I J : Type) := Finset I × Layers I J

def solve : ℕ → Finset I → Layers I J → Prog G R (Result I J)
  | 0,A,U => .done (A,U)
  | k+1,A,U =>
    (cache π (requests U)).bind fun table =>
      match walk table l U (X.card+1) (X \ A) with
      | .stuck _ => .done (A,U)
      | .added i V => solve k (insert i A) V

def plan : Prog G R (Result I J) :=
  solve π l X X.card ∅ (fun _ => ∅)

theorem solve_pure (k : ℕ) (A : Finset I) (U : Layers I J) :
    (solve π l X k A U : Prog G R (Result I J)).Pure := by
  induction k generalizing A U with
  | zero => exact True.intro
  | succ k ih =>
    rw [solve]
    apply (cache_pure π _).bind
    intro table
    split
    · exact True.intro
    exact ih _ _

theorem solve_safe (E : Env G R) (w : Rate) (k : ℕ) (A : Finset I) (U : Layers I J) :
    (solve π l X k A U).Safe E w (k*(batch (Fintype.card I) (Fintype.card J)*w.test))
      (· = fill (singleTest π E.test) l X k A U) := by
  induction k generalizing A U with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm (k * _),solve,fill]
    have hc := cache_safe π (requests U) E w
    rw [requests_length] at hc
    apply hc.bind
    intro table htab
    rw [walk_eq htab]
    cases walk (singleTest π E.test) l U (X.card+1) (X \ A) with
    | stuck _ => rfl
    | added i V => exact ih _ _

theorem plan_pure : (plan π l X : Prog G R (Result I J)).Pure :=
  solve_pure π l X _ _ _

theorem plan_safe (E : Env G R) (w : Rate) :
    (plan π l X).Safe E w
      (Fintype.card I*(batch (Fintype.card I) (Fintype.card J)*w.test))
      (· = pack (singleTest π E.test) l X) :=
  (solve_safe π l X E w X.card ∅ (fun _ => ∅)).mono
    (Nat.mul_le_mul_right _ (card_le_univ X)) (fun _ => id)

end Tight.Packing.Oracle

namespace Tight.FiniteLP.Stage
open Tight.Packing Tight.Packing.Oracle Tight.Exec Finset

variable {I R : Type} [DecidableEq I] [Fintype I] [Encodable I]
    (s : Stage) (u : Point I) (A : Finset I)

def queryRes : Prog I R Bool :=
  let X := anchor s.optLabel (s.reserve u) A
  (plan Prod.fst (s.edges I) X).bind fun ans =>
    .done (decide (A ⊆ s.sparseSet u) && decide (ans.1 = X))

def labelBound (n : ℕ) := n * (s.M+1)
def resCost (w : Rate) (n : ℕ) :=
  s.labelBound n * (batch (s.labelBound n) s.M * w.test)

lemma label_count (I : Type) [Fintype I] :
    Fintype.card (s.Label I) = s.labelBound (Fintype.card I) := by
  simp [Label,labelBound,Fintype.card_option]

theorem queryRes_pure : (s.queryRes u A : Prog I R Bool).Pure :=
  (plan_pure _ _ _).bind fun _ => True.intro

theorem queryRes_safe (E : Env I R) (w : Rate) :
    (s.queryRes u A).Safe E w (s.resCost w (Fintype.card I)) (· = s.resTest u E.test A) := by
  have h := plan_safe Prod.fst (s.edges I) (anchor s.optLabel (s.reserve u) A) E w
  rw [s.label_count,Fintype.card_fin] at h
  exact h.bind (c := 0) (by rintro _ rfl; rfl)

theorem major_resCost (w : Rate) : Major (s.resCost w) := by
  have h : Major s.labelBound := Major.size.mul (Major.const (s.M+1))
  exact h.mul ((h.mul ((Major.const s.M).mul (h.add (Major.const 1)))).mul
    (Major.const w.test))

end Tight.FiniteLP.Stage

#print axioms Tight.Packing.Oracle.plan_safe
#print axioms Tight.FiniteLP.Stage.queryRes_pure
#print axioms Tight.FiniteLP.Stage.queryRes_safe
#print axioms Tight.FiniteLP.Stage.major_resCost
