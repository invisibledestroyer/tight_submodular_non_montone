import PackExchange
import Mathlib.Data.Finset.SDiff

/-! The exchanges which survive the backward steps of label packing. -/
namespace Tight.Packing
open Finset
variable {I : Type} [DecidableEq I]

def exchangeSet (test : Finset I → Bool) (A : Finset I) (i : I) :=
  A.filter fun j => test (insert i (A.erase j))

namespace Independent
variable {P : Finset I → Prop} (M : Independent P)
  {test : Finset I → Bool} (ht : ∀ U, test U = true ↔ P U)
  {A B : Finset I} {i j : I}

include ht in
lemma mem_exchange : j ∈ exchangeSet test A i ↔ j ∈ A ∧ P (insert i (A.erase j)) := by
  simp [exchangeSet,ht]

include M ht

lemma dependent (ha : P A) (hn : ¬P (insert i A)) :
    ¬P (insert i (exchangeSet test A i)) := by
  intro hc
  let C := exchangeSet test A i
  have hs : C ⊆ A := filter_subset _ _
  have hh : C.card < A.card := by
    by_contra! h
    have he := eq_of_subset_of_card_le hs h
    exact hn (by rw [← he]; exact hc)
  have hl : (insert i C).card ≤ A.card := (card_insert_le _ _).trans hh
  obtain ⟨D,hd,hcd,hda,he⟩ := M.extend hc ha hl
  have hdi := hcd (mem_insert_self i C)
  have hx : ¬ A ⊆ D := fun h => hn (M.down (insert_subset hdi h) hd)
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hx
  have eq : D = insert i (A.erase j) := by
    apply eq_of_subset_of_card_le
    · intro e he'
      by_cases h : e = i
      · exact mem_insert.mpr (.inl h)
      have hea : e ∈ A := (mem_union.mp (hda he')).elim
        (fun h' => hs ((mem_insert.mp h').resolve_left h)) id
      exact mem_insert_of_mem (mem_erase.mpr ⟨by rintro rfl; contradiction,hea⟩)
    rw [he]
    exact (card_insert_le _ _).trans (card_erase_lt_of_mem hj)
  have hjc : j ∈ C := (mem_exchange ht).mpr ⟨hj,eq ▸ hd⟩
  exact hj' (hcd (mem_insert_of_mem hjc))

/-- If all the original exchange partners remain in a layer, each is still
exchangeable. No requirement on the other members of the modified layer. -/
lemma survive (ha : P A) (hn : ¬P (insert i A))
    (hb : P B) (hs : exchangeSet test A i ⊆ B) (hj : j ∈ exchangeSet test A i) :
    P (insert i (B.erase j)) := by
  by_contra hno
  let C := exchangeSet test A i
  have hc : P (insert i (C.erase j)) := by
    apply M.down _ ((mem_exchange ht).mp hj).2
    exact insert_subset (mem_insert_self _ _) ((erase_subset_erase _ (filter_subset _ _)).trans (subset_insert _ _))
  have hbad : P (insert j (insert i (C.erase j))) := by
    apply M.outside hb (hs hj) hc
    intro k hk hk'
    rcases mem_insert.mp hk with h|h
    · subst k
      assumption
    exact (hk' (mem_erase.mpr ⟨(mem_erase.mp h).1,hs (mem_erase.mp h).2⟩)).elim
  rw [insert_comm,insert_erase hj] at hbad
  exact M.dependent ht ha hn hbad

end Independent
end Tight.Packing
#print axioms Tight.Packing.Independent.survive
