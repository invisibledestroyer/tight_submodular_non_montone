import PackCircuit
import Mathlib.Combinatorics.Hall.Finite

/-! The pairing used in §6.4. Common elements have singleton neighborhoods.
Every other element is spanned by its exchange partners in a full base. -/
namespace Tight.Packing.Independent
open Finset
variable {I : Type} [DecidableEq I] {P : Finset I → Prop}
  (M : Independent P) {A B W : Finset I}

include M

/-- Hall's condition follows by augmenting the union of the neighborhoods.
The left set only needs to be independent. -/
theorem exchange_pair (ha : P A) (hb : P B) (hmax : ∀ X, P X → X.card ≤ B.card) :
    ∃ φ : I → I, Set.InjOn φ ↑A ∧ (∀ i ∈ A, φ i ∈ B) ∧
      (∀ i ∈ A, i ∈ B → φ i = i) ∧
      (∀ i ∈ A, P (insert i (B.erase (φ i)))) := by
  classical
  let N : A → Finset I := fun i =>
    B.filter fun z => ((i : I) ∈ B → z = (i : I)) ∧ P (insert (i : I) (B.erase z))
  have hall : ∀ S : Finset A, S.card ≤ (S.biUnion N).card := by
    intro S
    let X := S.image (fun i : A => (i : I))
    have hX : X ⊆ A := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact i.property
    have hN : S.biUnion N ⊆ B := by
      intro z hz
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
      exact (mem_filter.mp hi).1
    by_contra! h
    have hc : X.card = S.card := card_image_of_injective S Subtype.coe_injective
    obtain ⟨x,hx,hout,hins⟩ := M.aug (M.down hN hb) (M.down hX ha) (h.trans_eq hc.symm)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hn : (i : I) ∉ B := by
      intro hin
      apply hout
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hin,fun _ => rfl,by rwa [insert_erase hin]⟩⟩
    have hd : ¬P (insert (i : I) B) := by
      intro hgood
      have hbad := hmax _ hgood
      rw [card_insert_of_notMem hn] at hbad
      omega
    let test := fun X => decide (P X)
    have ht : ∀ X, test X = true ↔ P X := by simp [test]
    apply M.dependent ht hb hd
    apply M.down _ hins
    apply insert_subset_insert
    intro z hz
    obtain ⟨hzB,hzP⟩ := (mem_exchange ht).mp hz
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hzB,fun h => (hn h).elim,hzP⟩⟩
  obtain ⟨f,hf,hN⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  let φ : I → I := fun i => if hi : i ∈ A then f ⟨i,hi⟩ else i
  have hf' (i : I) (hi : i ∈ A) : φ i ∈ B ∧ (i ∈ B → φ i = i) ∧
      P (insert i (B.erase (φ i))) := by
    simp only [φ,dif_pos hi]
    exact mem_filter.mp (hN ⟨i,hi⟩)
  refine ⟨φ,?_,fun i hi => (hf' i hi).1,fun i hi => (hf' i hi).2.1,
    fun i hi => (hf' i hi).2.2⟩
  intro i hi j hj he
  change i ∈ A at hi
  change j ∈ A at hj
  simp only [φ,dif_pos hi,dif_pos hj] at he
  exact congrArg Subtype.val (hf he)

/-- Lemma 8, including surjectivity and preservation of the base cardinality. -/
theorem pair_bases (ha : P A) (hb : P B) (hmax : ∀ X, P X → X.card ≤ B.card)
    (hcard : A.card = B.card) :
    ∃ φ : I → I, Set.InjOn φ ↑A ∧ A.image φ = B ∧
      (∀ i ∈ A, i ∈ B → φ i = i) ∧
      (∀ i ∈ A, P (insert i (B.erase (φ i))) ∧
        (insert i (B.erase (φ i))).card = B.card) := by
  obtain ⟨φ,hφ,hmem,hfix,hswap⟩ := M.exchange_pair ha hb hmax
  refine ⟨φ,hφ,?_,hfix,?_⟩
  · exact eq_of_subset_of_card_le (image_subset_iff.mpr hmem)
      (by rw [card_image_of_injOn hφ,hcard])
  intro i hi
  have hn : i ∉ B.erase (φ i) := by
    intro h
    obtain ⟨hne,hin⟩ := mem_erase.mp h
    exact hne (hfix i hi hin).symm
  refine ⟨hswap i hi,?_⟩
  rw [card_insert_of_notMem hn, card_erase_add_one (hmem i hi)]

/-- Complete a current independent set W before pairing it to base A. Once
the assigned partner has been erased, i is absent and may be inserted. -/
theorem pair_partial (ha : P A) (hmax : ∀ X, P X → X.card ≤ A.card) (hw : P W) :
    ∃ (B : Finset I) (φ : I → I), P B ∧ W ⊆ B ∧ B.card = A.card ∧
      Set.InjOn φ ↑A ∧ (∀ i ∈ A, φ i ∈ B) ∧
      (∀ i ∈ A, i ∈ W → φ i = i) ∧
      (∀ i ∈ A, i ∉ W.erase (φ i)) ∧
      (∀ i ∈ A, P (insert i (W.erase (φ i)))) := by
  obtain ⟨B,hb,hs,_,he⟩ := M.extend hw ha (hmax _ hw)
  obtain ⟨φ,hφ,hmem,hfix,hswap⟩ := M.exchange_pair ha hb
    (fun X hX => (hmax X hX).trans_eq he.symm)
  refine ⟨B,φ,hb,hs,he,hφ,hmem,fun i hi hw' => hfix i hi (hs hw'),?_,?_⟩
  · intro i hi hin
    obtain ⟨hneq,hw'⟩ := mem_erase.mp hin
    exact hneq (hfix i hi (hs hw')).symm
  intro i hi
  exact M.down (insert_subset_insert i (erase_subset_erase _ hs)) (hswap i hi)

end Tight.Packing.Independent
#print axioms Tight.Packing.Independent.exchange_pair
#print axioms Tight.Packing.Independent.pair_bases
#print axioms Tight.Packing.Independent.pair_partial
