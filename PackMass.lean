import PackAnchor

namespace Tight.Packing
open Finset
variable {I J G : Type} [DecidableEq I] [Fintype J] [DecidableEq J] [DecidableEq G]

/-- Fractional rank constraints, with explicit witnesses. -/
def Fits (P : Finset I → Prop) (x : I → ℝ) :=
  ∀ Y : Finset I, ∃ A ⊆ Y, P A ∧ (∑ i ∈ Y, x i) ≤ A.card

variable {P : Finset I → Prop} {test : Finset I → Bool} {l : List (I × J)}
    {x : I → ℝ}

lemma fits_rank (ht : ∀ Y, test Y = true ↔ P Y) (h : Fits P x) (Y : Finset I) :
    (∑ i ∈ Y, x i) ≤ (rank test Y:ℝ) := by
  obtain ⟨A,hs,hp,hv⟩ := h Y
  exact hv.trans (Nat.cast_le.mpr (le_rank ht hp hs))

lemma mass_cut (M : Independent P) (ht : ∀ Y, test Y = true ↔ P Y) (hl : ∀ z, z ∈ l)
    (X : Finset I) (w : I → ℝ) (hw : ∀ i ∈ X, w i ≤ 1)
    (hc : ∀ Z ⊆ X, (∑ i ∈ Z, w i) ≤ (Fintype.card J:ℝ) * rank test Z) :
    (∑ i ∈ X, w i) ≤ ((pack test l X).1.card:ℝ) := by
  obtain ⟨Z,hZ,he⟩ := rank_cut ht M hl X
  rw [he,Nat.cast_add,Nat.cast_mul,← sum_sdiff hZ]
  apply add_le_add _ (hc Z hZ)
  simpa using sum_le_sum (s := X \ Z) (fun i hi => hw i (mem_sdiff.mp hi).1)

variable {Q : Finset G → Prop} {e : I ↪ G} {H : Finset G} {S : Finset I}

lemma anchor_completion (N : Independent Q) (hH : Q H) (hne : ∀ i, e i ∉ H)
    {B : Finset G} (hb : Q B) (hs : B ⊆ anchor e H S) :
    ∃ A ⊆ S, Q (anchor e H A) ∧ B.card ≤ H.card + A.card := by
  classical
  let W := S.powerset.filter fun A => Q (anchor e H A)
  have he : W.Nonempty := ⟨∅,mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),by simpa [anchor] using hH⟩⟩
  obtain ⟨A,ha,hm⟩ := exists_max_image W card he
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  have hA := mem_powerset.mp h₁
  refine ⟨A,hA,h₂,?_⟩
  rw [← anchor_card hne]
  by_contra! hc
  obtain ⟨z,hz,hn,hp⟩ := N.aug h₂ hb hc
  obtain ⟨i,hi,hn',rfl⟩ := anchor_more hs hz hn
  have hh := hm (insert i A) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hA),
    by rwa [anchor_insert]⟩)
  rw [card_insert_of_notMem hn'] at hh
  omega

end Tight.Packing
#print axioms Tight.Packing.mass_cut
#print axioms Tight.Packing.anchor_completion
