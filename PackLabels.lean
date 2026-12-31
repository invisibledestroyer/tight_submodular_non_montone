import PackRank

namespace Tight.Packing
open Finset
variable {I G : Type} [DecidableEq I] [DecidableEq G]
  {P : Finset G → Prop} {test : Finset G → Bool}

def single (π : I → G) (P : Finset G → Prop) (A : Finset I) :=
  (A.image π).card = A.card ∧ P (A.image π)

def singleTest (π : I → G) (test : Finset G → Bool) (A : Finset I) :=
  decide ((A.image π).card = A.card) && test (A.image π)

variable (π : I → G) (M : Independent P) (ht : ∀ Y, test Y = true ↔ P Y)

include ht in
lemma singleTest_spec (A : Finset I) :
    singleTest π test A = true ↔ single π P A := by simp [singleTest,single,ht]

include M in
lemma single_matroid : Independent (single π P) := by
  constructor
  · simp [single,M.empty]
  · intro A B h hb
    exact ⟨card_image_of_injOn ((card_image_iff.mp hb.1).mono (show (A:Set I) ⊆ B from h)),
      M.down (image_mono π h) hb.2⟩
  intro A B ha hb hl
  obtain ⟨x,hx,hn,hp⟩ := M.aug ha.2 hb.2 (by rw [ha.1,hb.1]; exact hl)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hne : i ∉ A := fun h => hn (mem_image_of_mem _ h)
  refine ⟨i,hi,hne,?_⟩
  rw [single,image_insert,card_insert_of_notMem hn,card_insert_of_notMem hne,ha.1]
  exact ⟨rfl,hp⟩

lemma representatives (X : Finset I) {Y : Finset G} (h : Y ⊆ X.image π) :
    ∃ A ⊆ X, A.image π = Y ∧ A.card = Y.card := by
  induction Y using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,by simp,rfl⟩
  | @insert y Y hy ih =>
    obtain ⟨A,ha,he,hc⟩ := ih ((subset_insert y Y).trans h)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (h (mem_insert_self y Y))
    have hn : x ∉ A := fun h' => hy (he ▸ mem_image_of_mem π h')
    refine ⟨insert x A,insert_subset hx ha,by rw [image_insert,he],?_⟩
    rw [card_insert_of_notMem hn,card_insert_of_notMem hy,hc]

include ht in
lemma single_rank (X : Finset I) :
    rank (singleTest π test) X = rank test (X.image π) := by
  have hs := singleTest_spec π ht
  apply le_antisymm
  · apply rank_le hs
    intro A ha hx
    rw [← ha.1]
    exact le_rank ht ha.2 (image_mono π hx)
  apply rank_le ht
  intro Y hy hx
  obtain ⟨A,ha,he,hc⟩ := representatives π X hx
  rw [← hc]
  exact le_rank hs (by rw [single,he,hc]; exact ⟨rfl,hy⟩) ha

end Tight.Packing
#print axioms Tight.Packing.single_matroid
#print axioms Tight.Packing.single_rank
