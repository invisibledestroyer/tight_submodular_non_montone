import PackProposal

namespace Tight.Packing
open Finset
variable {I : Type} [DecidableEq I] {A B C D : Finset I}

def diff (A B : Finset I) := (A \ B) ∪ (B \ A)

lemma mem_diff (e : I) : e ∈ diff A B ↔ ¬(e ∈ A ↔ e ∈ B) := by
  simp only [diff,mem_union,mem_sdiff]
  tauto

lemma gap_shrinks {i : I} (hi : ¬(i ∈ A ↔ i ∈ B)) (hc : i ∈ C ↔ i ∈ B)
    (hs : ∀ e, (e ∈ A ↔ e ∈ B) → (e ∈ C ↔ e ∈ B)) :
    (diff C B).card < (diff A B).card := by
  apply card_lt_card
  exact ⟨fun e he => (mem_diff _).mpr (mt (hs e) ((mem_diff _).mp he)),
    fun h => (mem_diff i).mp (h ((mem_diff i).mpr hi)) hc⟩

lemma front {i : I} (ha : i ∈ A) (hb : i ∉ B) :
    (diff (A.erase i) B).card < (diff A B).card := by
  apply gap_shrinks (i := i) (by simp [ha,hb]) (by simp [hb])
  intro e he
  by_cases h : e = i
  · simp [h,hb]
  simp [h,he]

lemma back {i : I} (ha : i ∉ A) (hb : i ∈ B) :
    (diff (insert i A) B).card < (diff A B).card := by
  apply gap_shrinks (i := i) (by simp [ha,hb]) (by simp [hb])
  intro e he
  by_cases h : e = i
  · simp [h,hb]
  simp [h,he]

lemma Change.flip (h : Change A B C D) : Change B A D C := by
  cases h with
  | drop i ha hb => exact .gain i hb ha
  | gain i ha hb => exact .drop i hb ha
  | swap i j ha hb hc hd => exact .swap j i hd hc hb ha

lemma Change.left (h : Change A B C D) :
    (diff C B).card < (diff A B).card := by
  cases h with
  | drop i ha hb => exact front ha hb
  | gain i ha hb => exact back ha hb
  | swap i j ha hb hc hd =>
    exact (back (fun h => hc (mem_of_mem_erase h)) hd).trans (front ha hb)

lemma Change.right (h : Change A B C D) :
    (diff A D).card < (diff A B).card := by
  have eq (X Y : Finset I) : diff X Y = diff Y X := union_comm _ _
  rw [eq A D,eq A B]
  exact h.flip.left

lemma diff_bound {l : List I} (hl : ∀ e, e ∈ l) (A B : Finset I) :
    (diff A B).card ≤ l.length :=
  (card_le_card (show diff A B ⊆ l.toFinset from
    fun e _ => List.mem_toFinset.mpr (hl e))).trans (List.toFinset_card_le l)

lemma diff_zero (h : (diff A B).card = 0) : A = B := by
  ext e
  by_contra hn
  have he := (mem_diff e).mpr hn
  rw [card_eq_zero.mp h] at he
  exact notMem_empty _ he

end Tight.Packing
#print axioms Tight.Packing.Change.left
#print axioms Tight.Packing.Change.right
