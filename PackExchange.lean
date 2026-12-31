import Greedy

/-! The exchange used for §7.3 works directly on independent sets.
A single transfer takes the place of exchanging with a dummy. -/
namespace Tight.Packing
open Finset
variable {I : Type} [DecidableEq I]

structure Independent (P : Finset I → Prop) : Prop where
  empty : P ∅
  down : ∀ {A B}, A ⊆ B → P B → P A
  aug : ∀ {A B}, P A → P B → A.card < B.card → ∃ i ∈ B, i ∉ A ∧ P (insert i A)

lemma ofMat {n : ℕ} (M : Greedy.Mat n) : Independent M.ind :=
  ⟨M.empty,M.down,M.aug⟩

namespace Independent
variable {P : Finset I → Prop} (M : Independent P)
variable {A B C : Finset I} {i : I}
include M

lemma extend {A B : Finset I} (ha : P A) (hb : P B) (hc : A.card ≤ B.card) :
    ∃ D, P D ∧ A ⊆ D ∧ D ⊆ A ∪ B ∧ D.card = B.card := by
  rcases hc.eq_or_lt with he|hl
  · exact ⟨A,ha,Subset.rfl,subset_union_left,he⟩
  obtain ⟨e,he,hn,hi⟩ := M.aug ha hb hl
  have hs : (insert e A).card = A.card+1 := card_insert_of_notMem hn
  obtain ⟨D,hd,had,hdb,heq⟩ := extend hi hb (by omega)
  refine ⟨D,hd,(subset_insert _ _).trans had,hdb.trans ?_,heq⟩
  exact union_subset (insert_subset (mem_union_right _ he) subset_union_left) subset_union_right
termination_by B.card - A.card
decreasing_by omega

/-- A family of elements which cannot augment A-i also cannot span i. -/
lemma outside (ha : P A) (hi : i ∈ A) (hc : P C)
    (hb : ∀ j ∈ C, j ∉ A.erase i → ¬P (insert j (A.erase i))) : P (insert i C) := by
  have hn := M.down (erase_subset i A) ha
  have small : C.card ≤ (A.erase i).card := by
    by_contra! h
    obtain ⟨j,hj,hj',h'⟩ := M.aug hn hc h
    exact hb j hj hj' h'
  have lt := card_erase_lt_of_mem hi
  obtain ⟨D,hd,hcd,hda,he⟩ := M.extend hc ha (small.trans lt.le)
  by_contra h
  have hi' : i ∉ D := fun h' => h (M.down (insert_subset h' hcd) hd)
  obtain ⟨j,hj,hj',h'⟩ := M.aug hn hd (lt.trans_eq he.symm)
  rcases mem_union.mp (hda hj) with h₁ | h₂
  · exact hb j h₁ hj' h'
  exact hj' (mem_erase.mpr ⟨by rintro rfl; exact hi' hj,h₂⟩)

/-- Find an exchange partner in B whenever the direct transfer fails. -/
lemma symmetric (ha : P A) (hb : P B) (hi : i ∈ A) (hout : i ∉ B)
    (hn : ¬ P (insert i B)) :
    ∃ j ∈ B, j ∉ A ∧ P (insert j (A.erase i)) ∧ P (insert i (B.erase j)) := by
  classical
  let C := B.filter fun j => j ∈ A ∨ ¬P (insert j (A.erase i))
  have hc : C ⊆ B := filter_subset _ _
  have ho := M.outside ha hi (M.down hc hb) (by
    intro j hj hj'
    exact (mem_filter.mp hj).2.resolve_left fun h =>
      hj' (mem_erase.mpr ⟨by rintro rfl; exact hout (hc hj),h⟩))
  have hlt : C.card < B.card := by
    by_contra! h
    exact hn ((eq_of_subset_of_card_le hc h) ▸ ho)
  have hs : (insert i C).card ≤ B.card := (card_insert_le _ _).trans hlt
  obtain ⟨D,hd,hcd,hdb,he⟩ := M.extend ho hb hs
  have hi' := hcd (mem_insert_self i C)
  have hx : ¬ B ⊆ D := fun h => hn (M.down (insert_subset hi' h) hd)
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hx
  have hne : j ≠ i := by rintro rfl; contradiction
  have hjc : j ∉ C := fun h => hj' (hcd (mem_insert_of_mem h))
  have hz := not_or.mp (show ¬ (j ∈ A ∨ ¬P (insert j (A.erase i))) from
    fun h => hjc (mem_filter.mpr ⟨hj,h⟩))
  refine ⟨j,hj,hz.1,not_not.mp hz.2,?_⟩
  have heq : D = insert i (B.erase j) := by
    apply eq_of_subset_of_card_le
    · intro e he'
      by_cases h : e = i
      · exact mem_insert.mpr (.inl h)
      have heb : e ∈ B := (mem_union.mp (hdb he')).elim
        (fun h' => hc ((mem_insert.mp h').resolve_left h)) id
      exact mem_insert_of_mem (mem_erase.mpr ⟨by rintro rfl; contradiction,heb⟩)
    rw [he]
    exact (card_insert_le _ _).trans (by have := card_erase_lt_of_mem hj; omega)
  rwa [← heq]

end Independent
end Tight.Packing
#print axioms Tight.Packing.Independent.symmetric
