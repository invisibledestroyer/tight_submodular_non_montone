import PackLabels

namespace Tight.Packing
open Finset
variable {I J G : Type} [DecidableEq I] [Fintype J] [DecidableEq J] [DecidableEq G]
  {P : Finset I → Prop} {test : Finset I → Bool} {l : List (I × J)}
  (M : Independent P) (ht : ∀ Y, test Y = true ↔ P Y) (hl : ∀ z, z ∈ l)
include M ht hl

lemma can_iff (X : Finset I) :
    Can P J X ↔ ∀ Z ⊆ X, Z.card ≤ Fintype.card J * rank test Z := by
  constructor
  · rintro ⟨U,hU⟩ Z hZ
    simpa only [inter_eq_left.mpr hZ] using layer_bound ht M hU Z
  intro h
  obtain ⟨Z,hZ,he⟩ := rank_cut ht M hl X
  obtain ⟨hs,ha,_⟩ := pack_spec test l X M ht hl
  have hc : X.card ≤ (pack test l X).1.card := by
    rw [he]
    have hi := card_sdiff_add_card_inter X Z
    rw [inter_eq_right.mpr hZ] at hi
    have hb := h Z hZ
    omega
  rw [eq_of_subset_of_card_le hs hc] at ha
  exact ⟨_,ha⟩

omit M ht hl in
theorem capacity {Q : Finset G → Prop} {oracle : Finset G → Bool}
    (π : I → G) (N : Independent Q) (ho : ∀ Y, oracle Y = true ↔ Q Y)
    (full : ∀ z, z ∈ l) (X : Finset I) :
    Can (single π Q) J X ↔
      ∀ Y : Finset G, (X.filter fun i => π i ∈ Y).card ≤ Fintype.card J * rank oracle Y := by
  rw [can_iff (single_matroid π N) (singleTest_spec π ho) full]
  simp only [single_rank π ho]
  constructor
  · intro h Y
    let Z := X.filter fun i => π i ∈ Y
    have hs : Z.image π ⊆ Y := by
      intro g hg
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
      exact (mem_filter.mp hi).2
    exact (h Z (filter_subset _ _)).trans (Nat.mul_le_mul_left _
      (rank_le ho (fun _ hA hs' => le_rank ho hA (hs'.trans hs))))
  intro h Z hz
  exact (card_le_card (show Z ⊆ X.filter (fun i => π i ∈ Z.image π) from
    fun i hi => mem_filter.mpr ⟨hz hi,mem_image_of_mem _ hi⟩)).trans (h _)

end Tight.Packing
#print axioms Tight.Packing.capacity
