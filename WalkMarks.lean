import WalkBase
import Mathlib.Data.Nat.Log

/-! Pending fractional marks are counted outside the current part.
Each unfinished smaller branch reserves two marks for the larger branch. -/
namespace Tight.GridRound
open Finset
variable {V : Type} [DecidableEq V] {q k : ℕ} {z y : V → ℕ} {S E T : Finset V}

def Room (q k : ℕ) (z : V → ℕ) (S E : Finset V) :=
  (S ∩ E).card ≤ 2 ∧
    (E.Nonempty → (frac q z (S \ E)).card + 2*Nat.log 2 E.card + 2 ≤ k)

lemma frac_split_bound (q : ℕ) (hoff : ∀ x, x ∉ E → y x = z x)
    (hmark : ∀ x, x ∉ E → (x ∈ T ↔ x ∈ S)) :
    (frac q y T).card ≤ (frac q z (S \ E)).card + (T ∩ E).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  obtain ⟨ht,hf⟩ := mem_filter.mp hx
  by_cases he : x ∈ E
  · exact mem_union_right _ (mem_inter.mpr ⟨ht,he⟩)
  rw [hoff x he] at hf
  exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(hmark x he).mp ht,he⟩,hf⟩)

lemma Room.width (h : Room q k z S E) (he : E.Nonempty) (ht : (T ∩ E).card ≤ 2)
    (hoff : ∀ x, x ∉ E → (x ∈ T ↔ x ∈ S)) : (frac q z T).card ≤ k := by
  refine (frac_split_bound (z := z) q (fun _ _ => rfl) hoff).trans ?_
  have := h.2 he
  omega

lemma Room.initial (hk : 2*Nat.log 2 E.card + 2 ≤ k) : Room q k z ∅ E := by
  constructor
  · simp
  intro _
  simpa [frac] using hk

lemma Room.start [Fintype V] (hk : 2*Nat.log 2 (Fintype.card V) + 2 ≤ k) :
    Room q k z ∅ E := by
  apply Room.initial
  have := Nat.log_mono_right (b := 2) (card_le_univ E)
  omega

end Tight.GridRound
#print axioms Tight.GridRound.Room.width
#print axioms Tight.GridRound.Room.start
