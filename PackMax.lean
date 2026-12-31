import PackWalk

namespace Tight.Packing
open Finset
variable {I J : Type} [DecidableEq I] [Fintype J]
  {P : Finset I → Prop} {test : Finset I → Bool}
  {U V : Layers I J} {A B X Z : Finset I}

lemma closed_tally (M : Independent P) (ht : ∀ Y, test Y = true ↔ P Y)
    (ha : Packed P A U) (h : Blocked P U Z) (hg : grow test U Z = Z)
    (hb : Packed P B V) : (Z ∩ B).card ≤ (Z ∩ A).card := by
  rw [← hb.tally,← ha.tally]
  exact sum_le_sum fun j _ => closed_max M ht ha h hg (M.down inter_subset_right (hb.ind j))
    inter_subset_left j

lemma closed_bound (M : Independent P) (ht : ∀ Y, test Y = true ↔ P Y)
    (ha : Packed P A U) (h : Blocked P U Z) (hg : grow test U Z = Z)
    (hs : X \ A ⊆ Z) (hb : Packed P B V) (hx : B ⊆ X) : B.card ≤ A.card := by
  have ht' := closed_tally M ht ha h hg hb
  have ho : B \ Z ⊆ A \ Z := by
    intro i hi
    obtain ⟨hb',hz⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨by
      by_contra h'
      exact hz (hs (mem_sdiff.mpr ⟨hx hb',h'⟩)),hz⟩
  rw [inter_comm Z B,inter_comm Z A] at ht'
  have he := Nat.add_le_add (card_le_card ho) ht'
  rwa [card_sdiff_add_card_inter,card_sdiff_add_card_inter] at he

variable [DecidableEq J] (test : Finset I → Bool) (l : List (I × J)) (X : Finset I)

def fill : ℕ → Finset I → Layers I J → Finset I × Layers I J
  | 0, A, U => (A,U)
  | k+1, A, U =>
    match walk test l U (X.card+1) (X \ A) with
    | .stuck _ => (A,U)
    | .added i W => fill k (insert i A) W

def pack := fill test l X X.card ∅ (fun _ => ∅)

def Maximal (P : Finset I → Prop) (X : Finset I) (z : Finset I × Layers I J) : Prop :=
  z.1 ⊆ X ∧ Packed P z.1 z.2 ∧
    ∀ {B} {V : Layers I J}, Packed P B V → B ⊆ X → B.card ≤ z.1.card

variable (M : Independent P) (ht : ∀ Y, test Y = true ↔ P Y) (hl : ∀ z, z ∈ l)
include M ht hl

lemma fill_spec {k : ℕ} (ha : Packed P A U) (hs : A ⊆ X) (hk : X.card ≤ A.card+k) :
    Maximal P X (fill test l X k A U) := by
  induction k generalizing A U with
  | zero =>
    exact ⟨hs,ha,fun _ hb => (card_le_card hb).trans hk⟩
  | succ k ih =>
    have hw := walk_spec M ht hl ha hs (show X \ A ⊆ X from sdiff_subset)
      (k := X.card+1) (by omega)
    rw [fill]
    cases he : walk test l U (X.card+1) (X \ A) with
    | stuck Z =>
      rw [he,Answer] at hw
      exact ⟨hs,ha,fun hb hx => closed_bound M ht ha hw.2.2.1 hw.2.2.2 hw.1 hb hx⟩
    | added i W =>
      rw [he,Answer] at hw
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hw.1
      exact ih (hw.2.finish ha hn) (insert_subset hx hs) (by rw [card_insert_of_notMem hn]; omega)

theorem pack_spec : Maximal P X (pack test l X) :=
  fill_spec test l X M ht hl ⟨fun _ => M.empty,fun i => by simp [copies]⟩
    (empty_subset _) (by simp)

end Tight.Packing
#print axioms Tight.Packing.pack_spec
