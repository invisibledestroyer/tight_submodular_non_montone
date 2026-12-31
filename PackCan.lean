import PackMax

namespace Tight.Packing
open Finset
variable {I J : Type} [DecidableEq I] [Fintype J]
  {P : Finset I → Prop} {U : Layers I J} {A B X : Finset I}

def Can (P : Finset I → Prop) (J : Type) [Fintype J] (A : Finset I) :=
  ∃ U : Layers I J, Packed P A U

lemma Packed.down (M : Independent P) (h : Packed P A U) (hs : B ⊆ A) :
    Packed P B (fun j => B ∩ U j) := by
  refine ⟨fun j => M.down inter_subset_right (h.ind j),fun i => ?_⟩
  by_cases hi : i ∈ B
  · simpa [copies,hi,hs hi] using h.count i
  simp [copies,hi]

variable [DecidableEq J] {test : Finset I → Bool} {l : List (I × J)}
  (M : Independent P) (ht : ∀ Y, test Y = true ↔ P Y) (hl : ∀ z, z ∈ l)
include M ht hl

theorem can_matroid : Independent (Can P J) := by
  refine ⟨⟨fun _ => ∅,fun _ => M.empty,fun _ => by simp [copies]⟩,?_,?_⟩
  · rintro A B hs ⟨U,hU⟩
    exact ⟨_,hU.down M hs⟩
  rintro A B ⟨U,ha⟩ ⟨V,hb⟩ hc
  let X := A ∪ B
  have h : A ⊆ X := subset_union_left
  have hw := walk_spec M ht hl ha h (show X \ A ⊆ X from sdiff_subset)
    (k := X.card+1) (by omega)
  cases he : walk test l U (X.card+1) (X \ A) with
  | stuck Z =>
    rw [he,Answer] at hw
    exact (hc.not_ge (closed_bound M ht ha hw.2.2.1 hw.2.2.2 hw.1 hb subset_union_right)).elim
  | added i W =>
    rw [he,Answer] at hw
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hw.1
    exact ⟨i,(mem_union.mp hi).resolve_left hn,hn,W,hw.2.finish ha hn⟩

omit M ht hl in
def canTest (test : Finset I → Bool) (l : List (I × J)) (X : Finset I) :=
  decide ((pack test l X).1 = X)

lemma canTest_spec (X : Finset I) :
    canTest test l X = true ↔ Can P J X := by
  have hp := pack_spec test l X M ht hl
  rw [canTest,decide_eq_true_eq]
  constructor
  · intro he
    exact ⟨_,he ▸ hp.2.1⟩
  rintro ⟨U,hU⟩
  exact eq_of_subset_of_card_le hp.1 (hp.2.2 hU Subset.rfl)

lemma packed_output (h : Can P J X) : Packed P X (pack test l X).2 := by
  have he := (canTest_spec M ht hl X).mpr h
  rw [canTest,decide_eq_true_eq] at he
  have hp := (pack_spec test l X M ht hl).2.1
  rw [he] at hp
  exact hp

end Tight.Packing
#print axioms Tight.Packing.can_matroid
#print axioms Tight.Packing.canTest_spec
