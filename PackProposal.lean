import PackExchange

namespace Tight.Packing
open Finset
variable {I : Type} [DecidableEq I]

/-- The two possible changes to a pair. The first outcome changes only A,
the second changes only B. -/
inductive Change (A B : Finset I) : Finset I → Finset I → Prop
  | drop (i : I) (ha : i ∈ A) (hb : i ∉ B) : Change A B (A.erase i) (insert i B)
  | gain (i : I) (ha : i ∉ A) (hb : i ∈ B) : Change A B (insert i A) (B.erase i)
  | swap (i j : I) (ha : i ∈ A) (hb : i ∉ B) (hc : j ∉ A) (hd : j ∈ B) :
      Change A B (insert j (A.erase i)) (insert i (B.erase j))

variable (test : Finset I → Bool) (l : List I) (A B : Finset I)

/-- At most one direct insertion test and two tests per scanned partner. -/
def proposal : Finset I × Finset I :=
  match l.find? (fun i => decide (i ∈ A ∧ i ∉ B)) with
  | some i =>
    if test (insert i B) then (A.erase i,insert i B)
    else
      match l.find? (fun j => decide (j ∈ B ∧ j ∉ A) &&
          test (insert j (A.erase i)) && test (insert i (B.erase j))) with
      | some j => (insert j (A.erase i),insert i (B.erase j))
      | none => (A,B)
  | none =>
    match l.find? (fun j => decide (j ∈ B ∧ j ∉ A)) with
    | some j => (insert j A,B.erase j)
    | none => (A,B)

lemma proposal_spec {P : Finset I → Prop} (M : Independent P) (ht : ∀ U, test U = true ↔ P U)
    (hl : ∀ i, i ∈ l) (ha : P A) (hb : P B) (hne : A ≠ B) :
    Change A B (proposal test l A B).1 (proposal test l A B).2 ∧
      P (proposal test l A B).1 ∧ P (proposal test l A B).2 := by
  unfold proposal
  cases h : l.find? (fun i => decide (i ∈ A ∧ i ∉ B)) with
  | none =>
    have hsub : A ⊆ B := by
      intro e he
      by_contra h'
      exact (List.find?_eq_none.mp h e (hl e)) (decide_eq_true ⟨he,h'⟩)
    cases h' : l.find? (fun j => decide (j ∈ B ∧ j ∉ A)) with
    | none =>
      exact False.elim (hne (Subset.antisymm hsub (by
        intro e he
        by_contra hn
        exact (List.find?_eq_none.mp h' e (hl e)) (decide_eq_true ⟨he,hn⟩))))
    | some j =>
      have hw := List.find?_some h'
      simp only [decide_eq_true_eq] at hw
      obtain ⟨hjb,hja⟩ := hw
      exact ⟨.gain j hja hjb,M.down (insert_subset hjb hsub) hb,M.down (erase_subset j B) hb⟩
  | some i =>
    have hw := List.find?_some h
    simp only [decide_eq_true_eq] at hw
    obtain ⟨hia,hib⟩ := hw
    dsimp only
    split
    · rename_i hi
      exact ⟨.drop i hia hib,M.down (erase_subset i A) ha,(ht _).mp hi⟩
    rename_i hi
    obtain ⟨j,hj,hj',h₁,h₂⟩ := M.symmetric ha hb hia hib (mt (ht _).mpr hi)
    split
    · rename_i k hk
      have hw := List.find?_some hk
      simp only [Bool.and_eq_true,decide_eq_true_eq,ht] at hw
      exact ⟨.swap i k hia hib hw.1.1.2 hw.1.1.1,hw.1.2,hw.2⟩
    rename_i hnone
    exfalso
    apply List.find?_eq_none.mp hnone j (hl j)
    simp only [Bool.and_eq_true,decide_eq_true_eq,ht]
    exact ⟨⟨⟨hj,hj'⟩,h₁⟩,h₂⟩

end Tight.Packing
#print axioms Tight.Packing.proposal_spec
