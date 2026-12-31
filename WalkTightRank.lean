import WalkBase

/-! Submodularity for the integral rank capacities of the walk. -/
namespace Tight.GridRound
open Finset
variable {I : Type} [DecidableEq I] {P : Finset I → Prop} {test : Finset I → Bool}
    (M : Packing.Independent P) (ht : ∀ Y, test Y = true ↔ P Y)

include ht in
lemma rank_mono {A B : Finset I} (h : A ⊆ B) : Packing.rank test A ≤ Packing.rank test B :=
  Packing.rank_le ht (fun _ hp hs => Packing.le_rank ht hp (hs.trans h))

include ht in
lemma rank_card_le (A : Finset I) : Packing.rank test A ≤ A.card :=
  Packing.rank_le ht (fun _ _ hs => card_le_card hs)

include M ht in
lemma rank_witness (A : Finset I) :
    ∃ X ⊆ A, P X ∧ X.card = Packing.rank test A := by
  let D := A.powerset.filter (fun X => test X)
  have he : D.Nonempty := ⟨∅,mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),(ht _).mpr M.empty⟩⟩
  obtain ⟨X,hx,hmax⟩ := exists_max_image D card he
  obtain ⟨hs,hp⟩ := mem_filter.mp hx
  have h := mem_powerset.mp hs
  have hi := (ht _).mp hp
  exact ⟨X,h,hi,le_antisymm (Packing.le_rank ht hi h) (Packing.rank_le ht fun Y hy hY =>
    hmax Y (mem_filter.mpr ⟨mem_powerset.mpr hY,(ht _).mpr hy⟩))⟩

include M ht in
/-- Extend a basis of A ∩ B to one of A ∪ B. Its restrictions to A and B
count the old basis twice. -/
theorem rank_submod : SubCap (Packing.rank test) := by
  intro A B
  obtain ⟨X,hX,hx,ex⟩ := rank_witness M ht (A ∩ B)
  obtain ⟨Y,hY,hy,ey⟩ := rank_witness M ht (A ∪ B)
  have hs : X ⊆ A ∪ B := hX.trans (inter_subset_left.trans subset_union_left)
  obtain ⟨D,hd,hxd,hdy,ed⟩ := M.extend hx hy ((Packing.le_rank ht hx hs).trans_eq ey.symm)
  have he : (D ∩ A) ∪ (D ∩ B) = D := by
    have h := hdy.trans (union_subset hs hY)
    ext i
    simp only [mem_union,mem_inter]
    exact ⟨fun t => t.elim And.left And.left,
      fun t => (mem_union.mp (h t)).elim (fun e => .inl ⟨t,e⟩) (fun e => .inr ⟨t,e⟩)⟩
  have hx' : X ⊆ (D ∩ A) ∩ (D ∩ B) := fun i hi =>
    mem_inter.mpr ⟨mem_inter.mpr ⟨hxd hi,(mem_inter.mp (hX hi)).1⟩,
      mem_inter.mpr ⟨hxd hi,(mem_inter.mp (hX hi)).2⟩⟩
  have ha : (D ∩ A).card ≤ Packing.rank test A :=
    Packing.le_rank ht (M.down inter_subset_left hd) inter_subset_right
  have hb : (D ∩ B).card ≤ Packing.rank test B :=
    Packing.le_rank ht (M.down inter_subset_left hd) inter_subset_right
  have h := card_union_add_card_inter (D ∩ A) (D ∩ B)
  rw [he] at h
  have := card_le_card hx'
  omega

variable [Fintype I]

lemma originals_mono {A B : Finset (Option I)} (h : A ⊆ B) :
    originals A ⊆ originals B := fun i hi =>
  mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp hi).2⟩

lemma originals_union (A B : Finset (Option I)) :
    originals (A ∪ B) = originals A ∪ originals B := by
  ext i
  simp [originals]

lemma originals_inter (A B : Finset (Option I)) :
    originals (A ∩ B) = originals A ∩ originals B := by
  ext i
  simp [originals]

include M ht in
theorem capacity_submod (q : ℕ) : SubCap (capacity q test) := by
  intro A B
  by_cases ha : none ∈ A
  · by_cases hb : none ∈ B
    · simp [capacity,ha,hb]
    have h := Nat.mul_le_mul_left q (rank_mono ht
      (originals_mono (show A ∩ B ⊆ B from inter_subset_right)))
    simpa [capacity,ha,hb] using h
  by_cases hb : none ∈ B
  · have h := Nat.mul_le_mul_left q (rank_mono ht
      (originals_mono (show A ∩ B ⊆ A from inter_subset_left)))
    simpa [capacity,ha,hb,add_comm] using h
  have h := Nat.mul_le_mul_left q (rank_submod M ht (originals A) (originals B))
  simpa [capacity,ha,hb,originals_union,originals_inter,Nat.mul_add] using h

end Tight.GridRound
#print axioms Tight.GridRound.rank_submod
#print axioms Tight.GridRound.capacity_submod
