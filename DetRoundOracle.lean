import DetRoundCost

/-! Deterministic oracle implementations of a layer exchange proposal and
of a two-sided global endpoint comparison. -/
namespace Tight.DetRound
open Exec Finset Packing
variable {I R Ω : Type} [DecidableEq I]

def partnerProg (A B : Finset I) (i j : I) : Prog I R Bool :=
  .check (insert j (A.erase i)) fun x =>
    .check (insert i (B.erase j)) fun y =>
      .done (decide (j ∈ B ∧ j ∉ A) && x && y)

def proposalProg (l : List I) (A B : Finset I) : Prog I R (Finset I × Finset I) :=
  match l.find? (fun i => decide (i ∈ A ∧ i ∉ B)) with
  | some i =>
    .check (insert i B) fun ok =>
      if ok then .done (A.erase i,insert i B)
      else
        (Prog.first (partnerProg A B i) l).bind fun o =>
          .done (match o with
          | some j => (insert j (A.erase i),insert i (B.erase j))
          | none => (A,B))
  | none =>
    .done (match l.find? (fun j => decide (j ∈ B ∧ j ∉ A)) with
    | some j => (insert j A,B.erase j)
    | none => (A,B))

theorem proposal_pure (l : List I) (A B : Finset I) :
    (proposalProg l A B : Prog I R _).Pure := by
  rw [proposalProg]
  split
  · rename_i i _
    intro ok
    cases ok
    · exact (Prog.Pure.first (test := partnerProg A B i (R := R))
        (fun _ _ _ => True.intro) l).bind fun _ => True.intro
    exact True.intro
  exact True.intro

def proposalCost (n : ℕ) (w : Rate) : ℕ := w.test + n * (w.test + w.test)

theorem proposal_safe (E : Env I R) (w : Rate) (l : List I) (A B : Finset I) :
    (proposalProg l A B).Safe E w (proposalCost l.length w)
      (· = proposal E.test l A B) := by
  unfold proposalProg proposal
  cases l.find? (fun i => decide (i ∈ A ∧ i ∉ B)) with
  | none => rfl
  | some i =>
    simp only [Prog.Safe,proposalCost,Nat.add_sub_cancel_left]
    refine ⟨Nat.le_add_right _ _,?_⟩
    cases E.test (insert i B)
    · have hp (j : I) : (partnerProg A B i j).Safe E w (w.test + w.test)
          (· = (decide (j ∈ B ∧ j ∉ A) && E.test (insert j (A.erase i)) &&
            E.test (insert i (B.erase j)))) := by
        simp [partnerProg,Prog.Safe]
      exact (Prog.safe_first hp l).bind (c := 0) (by rintro _ rfl; rfl)
    rfl

variable [Fintype Ω] [Encodable Ω] [Field R] (le : R → R → Bool)
    (p : Ω → ℚ) (Z : Ω → Finset I) (l : List I) (S : Finset I) (L K : Mixture I)

def compareProg : Prog I R Bool :=
  (endpointProg p Z l S L).bind fun x =>
    (endpointProg p Z l S K).bind fun y => .done (le x y)

theorem compare_pure : (compareProg le p Z l S L K).Pure :=
  (endpoint_pure p Z l S L).bind fun _ => (endpoint_pure p Z l S K).bind fun _ => True.intro

def compareCost (d k : ℕ) (w : Rate) : ℕ := 2 * (d * (2^k*w.value))

theorem compare_safe (E : Env I R) (w : Rate) (hl : l.Nodup) {k : ℕ}
    (hl₁ : (active S L).card ≤ k) (hl₂ : (active S K).card ≤ k) :
    (compareProg le p Z l S L K).Safe E w (compareCost (Fintype.card Ω) k w)
      (· = compare le p Z l E.value S L K) := by
  rw [compareCost,two_mul,compareProg]
  have h (X : Mixture I) (hx : (active S X).card ≤ k) :=
    (endpoint_safe p Z l S X E w hl).mono (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hx))) (fun _ => id)
  apply (h L hl₁).bind
  rintro _ rfl
  exact (h K hl₂).bind (c := 0) (by rintro _ rfl; rfl)

end Tight.DetRound
#print axioms Tight.DetRound.proposal_safe
#print axioms Tight.DetRound.compare_safe
