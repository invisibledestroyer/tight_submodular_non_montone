import WalkZone

namespace Tight.GridRound
open Finset
variable {V : Type} [DecidableEq V] {E S : Finset V} {i j : V}

structure GoodPair (E S : Finset V) (i j : V) : Prop where
  hi : i ∈ E
  hj : j ∈ E
  ne : i ≠ j
  covers : S ∩ E ⊆ {i,j}

lemma GoodPair.flip (h : GoodPair E S i j) : GoodPair E S j i :=
  ⟨h.hj,h.hi,h.ne.symm,by rw [pair_comm]; exact h.covers⟩

lemma GoodPair.card (h : GoodPair E S i j) :
    ((insert i (insert j S)) ∩ E).card ≤ 2 := by
  have he : (insert i (insert j S)) ∩ E ⊆ {i,j} := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_inter.mp hx
    rcases mem_insert.mp hx with rfl|hh
    · simp
    rcases mem_insert.mp hh with rfl|hh
    · simp
    exact h.covers (mem_inter.mpr ⟨hh,he⟩)
  exact (card_le_card he).trans_eq (card_eq_two.mpr ⟨i,j,h.ne,rfl⟩)

lemma GoodPair.out (h : GoodPair E S i j) (x) (hx : x ∉ E) :
    x ∈ insert i (insert j S) ↔ x ∈ S := by
  have hi : x ≠ i := fun he => hx (he.symm ▸ h.hi)
  have hj : x ≠ j := fun he => hx (he.symm ▸ h.hj)
  simp [hi,hj]

variable [Fintype V] [Encodable V]

def choosePair (E S : Finset V) : Option (V × V) :=
  (Encodable.sortedUniv (V × V)).find? fun x =>
    decide (x.1 ∈ E ∧ x.2 ∈ E ∧ x.1 ≠ x.2 ∧ S ∩ E ⊆ {x.1,x.2})

theorem choosePair_spec (he : 1 < E.card) (hs : (S ∩ E).card ≤ 2) :
    ∃ i j, choosePair E S = some (i,j) ∧ GoodPair E S i j := by
  cases h : choosePair E S with
  | none =>
    obtain ⟨U,h1,h2,hc⟩ := exists_subsuperset_card_eq inter_subset_right hs he
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc
    exact (List.find?_eq_none.mp h (i,j) (Encodable.mem_sortedUniv _)
      (decide_eq_true ⟨h2 (by simp),h2 (by simp),hij,h1⟩)).elim
  | some p =>
    obtain ⟨i,j⟩ := p
    unfold choosePair at h
    have ht := List.find?_some h
    simp only [decide_eq_true_eq] at ht
    obtain ⟨hi,hj,hne,hsub⟩ := ht
    exact ⟨i,j,rfl,hi,hj,hne,hsub⟩
end Tight.GridRound
#print axioms Tight.GridRound.choosePair_spec
