import PackPull

namespace Tight.Packing
open Finset
variable {I J : Type} [DecidableEq I] [Fintype J]

def grow (test : Finset I → Bool) (U : Layers I J) (D : Finset I) :=
  D ∪ D.biUnion fun x => univ.biUnion fun j =>
    if x ∈ U j then ∅ else exchangeSet test (U j) x

def reaches (test : Finset I → Bool) (U : Layers I J) (D : Finset I) (v : I) (z : I × J) : Bool :=
  decide (z.1 ∈ D ∧ z.1 ∉ U z.2 ∧ v ∈ exchangeSet test (U z.2) z.1)

def accepts (test : Finset I → Bool) (U : Layers I J) (D : Finset I) (z : I × J) : Bool :=
  decide (z.1 ∈ D ∧ z.1 ∉ U z.2) && test (insert z.1 (U z.2))

def Blocked (P : Finset I → Prop) (U : Layers I J) (D : Finset I) :=
  ∀ x ∈ D, ∀ j, x ∉ U j → ¬P (insert x (U j))

variable {P : Finset I → Prop} {test : Finset I → Bool} {U : Layers I J}
  {D A X : Finset I} {x v : I} {j : J}

lemma mem_grow : v ∈ grow test U D ↔ v ∈ D ∨
    ∃ x ∈ D, ∃ j, x ∉ U j ∧ v ∈ exchangeSet test (U j) x := by
  have he (a : I) (j : J) :
      (v ∈ if a ∈ U j then (∅ : Finset I) else exchangeSet test (U j) a) ↔
        a ∉ U j ∧ v ∈ exchangeSet test (U j) a := by
    by_cases hh : a ∈ U j <;> simp [hh]
  simp [grow,mem_biUnion,he]

lemma grow_in (test : Finset I → Bool) (U : Layers I J) (D : Finset I) :
    D ⊆ grow test U D := subset_union_left

lemma reaches_in (hx : x ∈ D) (hj : x ∉ U j) :
    exchangeSet test (U j) x ⊆ grow test U D :=
  fun _ hv => mem_grow.mpr (.inr ⟨x,hx,j,hj,hv⟩)

lemma grow_inside (ha : Packed P A U) (hs : A ⊆ X) (hd : D ⊆ X) : grow test U D ⊆ X := by
  intro v hv
  rcases mem_grow.mp hv with h|⟨x,_,j,_,hj⟩
  · exact hd h
  exact hs (ha.inside j (mem_filter.mp hj).1)

lemma blocked_of_none (ht : ∀ X, test X = true ↔ P X) {l : List (I × J)}
    (hl : ∀ z, z ∈ l) (hn : l.find? (accepts test U D) = none) :
    Blocked P U D := by
  intro i hi k hk hp
  apply List.find?_eq_none.mp hn (i,k) (hl _)
  simp [accepts,hi,hk,ht,hp]

lemma pred_exists {l : List (I × J)} (hl : ∀ z, z ∈ l)
    (hv : v ∈ grow test U D) (ho : v ∉ D) :
    l.find? (reaches test U D v) ≠ none := by
  obtain ⟨i,hi,k,hk,he⟩ := (mem_grow.mp hv).resolve_left ho
  intro hn
  apply List.find?_eq_none.mp hn (i,k) (hl _)
  simp [reaches,hi,hk,he]

lemma closed_max (M : Independent P) (ht : ∀ X, test X = true ↔ P X)
    (ha : Packed P A U) (h : Blocked P U D) (hg : grow test U D = D)
    {Y : Finset I} (hy : P Y) (hs : Y ⊆ D) (j : J) :
    Y.card ≤ (D ∩ U j).card := by
  by_contra! hh
  obtain ⟨i,hi,hout,hp⟩ := M.aug (M.down inter_subset_right (ha.ind j)) hy hh
  have hd := hs hi
  have hn : i ∉ U j := fun hx => hout (mem_inter.mpr ⟨hd,hx⟩)
  apply M.dependent ht (ha.ind j) (h i hd j hn)
  apply M.down _ hp
  apply insert_subset (mem_insert_self _ _)
  intro e he
  exact mem_insert_of_mem (mem_inter.mpr ⟨hg ▸ (reaches_in hd hn he),(mem_filter.mp he).1⟩)

end Tight.Packing
#print axioms Tight.Packing.closed_max
