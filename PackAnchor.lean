import PackCapacity

namespace Tight.Packing
open Finset
variable {I G : Type} [DecidableEq I] [DecidableEq G]
    {P : Finset G → Prop} {test : Finset G → Bool}
    {e : I ↪ G} {H : Finset G} {S A B : Finset I}

/-- Contract the reserved labels H and restrict the remaining labels to e(S). -/
def anchor (e : I ↪ G) (H : Finset G) (A : Finset I) := H ∪ A.map e
def residual (P : Finset G → Prop) (e : I ↪ G) (H : Finset G) (S A : Finset I) :=
  A ⊆ S ∧ P (anchor e H A)
def residualTest (test : Finset G → Bool) (e : I ↪ G) (H : Finset G) (S A : Finset I) :=
  decide (A ⊆ S) && test (anchor e H A)

lemma residualTest_spec (ht : ∀ X, test X = true ↔ P X) (e : I ↪ G) (H : Finset G)
    (S A : Finset I) : residualTest test e H S A = true ↔ residual P e H S A := by
  simp [residualTest,residual,ht]

lemma anchor_mono (e : I ↪ G) (H : Finset G) (h : A ⊆ B) : anchor e H A ⊆ anchor e H B :=
  union_subset_union Subset.rfl (map_subset_map.mpr h)

lemma anchor_card (h : ∀ i : I, e i ∉ H) (A : Finset I) :
    (anchor e H A).card = H.card + A.card := by
  have hd : Disjoint H (A.map e) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx'
    exact h i hx
  rw [anchor,card_union_of_disjoint hd,card_map]

lemma anchor_insert (e : I ↪ G) (H : Finset G) (i : I) (A : Finset I) :
    anchor e H (insert i A) = insert (e i) (anchor e H A) := by
  simp [anchor,map_insert]

lemma anchor_more {X : Finset G} (hx : X ⊆ anchor e H B)
    {x : G} (hi : x ∈ X) (hn : x ∉ anchor e H A) :
    ∃ i ∈ B, i ∉ A ∧ e i = x := by
  obtain ⟨i,hb,he⟩ := mem_map.mp ((mem_union.mp (hx hi)).resolve_left
    (fun h => hn (mem_union_left _ h)))
  exact ⟨i,hb,fun ha => hn (mem_union_right _ (mem_map.mpr ⟨i,ha,he⟩)),he⟩

variable (M : Independent P) (hH : P H) (hne : ∀ i, e i ∉ H)
include M hH hne

theorem residual_matroid (S : Finset I) : Independent (residual P e H S) := by
  constructor
  · exact ⟨empty_subset _,by simpa [anchor] using hH⟩
  · intro A B h hb
    exact ⟨h.trans hb.1,M.down (anchor_mono e H h) hb.2⟩
  intro A B ha hb hl
  obtain ⟨x,hx,hn,hp⟩ := M.aug ha.2 hb.2
    (by rw [anchor_card hne,anchor_card hne]; omega)
  obtain ⟨i,hi,hi',rfl⟩ := anchor_more Subset.rfl hx hn
  exact ⟨i,hi,hi',insert_subset (hb.1 hi) ha.1,by rwa [anchor_insert]⟩

end Tight.Packing
#print axioms Tight.Packing.residual_matroid
