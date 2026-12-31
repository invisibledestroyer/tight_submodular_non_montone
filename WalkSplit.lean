import WalkZone
import WalkTight

/-! A separating tight cut makes two smaller subproblems.
Both orders are valid, so we can always process the smaller side first. -/
namespace Tight.GridRound
open Finset
variable {V : Type} [DecidableEq V] {q : ℕ} {z y : V → ℕ} {E A B L U W : Finset V}
    {r : Finset V → ℕ}

/-- A tight interval remains an interval after a walk entirely below
its lower cut or entirely outside its upper cut. -/
lemma stays (hlu : L ⊆ U) (hl : TightAt r z L) (hu : TightAt r z U)
    (he : E = frac q z (U \ L)) (hb : B ⊆ L ∨ Disjoint B U)
    {S T : Finset V} (h : Local B z S y T) : Zone r q y E := by
  refine ⟨L,U,hlu,h.tight hl (hb.imp_right (Disjoint.mono_right hlu)),
    h.tight hu (hb.imp_left (fun h' => h'.trans hlu)),?_⟩
  rw [he]
  ext i
  simp only [frac,mem_filter]
  apply and_congr_right
  intro hi
  have hn : i ∉ B := fun hi' => hb.elim (fun h' => (mem_sdiff.mp hi).2 (h' hi'))
    (fun h' => disjoint_left.mp h' hi' (mem_sdiff.mp hi).1)
  rw [h.off i hn]

def Follows (r : Finset V → ℕ) (q : ℕ) (z : V → ℕ) (A B : Finset V) :=
  ∀ {y S T}, Local A z S y T → Zone r q y B

lemma Follows.now (h : Follows r q z A B) : Zone r q z B := h (S := ∅) Local.refl

lemma Zone.split (hr : SubCap r) (hz : Feasible r z) (he : Zone r q z E)
    (hw : TightAt r z W) :
    Follows r q z (E ∩ W) (E \ (E ∩ W)) ∧ Follows r q z (E \ (E ∩ W)) (E ∩ W) := by
  obtain ⟨L,U,hlu,hl,hu,rfl⟩ := he
  let A := frac q z (U \ L) ∩ W
  let B := frac q z (U \ L) \ A
  let M := L ∪ (U ∩ W)
  have hm : TightAt r z M := tight_union hr hz hl (tight_inter hr hz hu hw)
  have hmu : M ⊆ U := union_subset hlu inter_subset_left
  have ha : A = frac q z (M \ L) := by
    ext i
    simp only [A,M,frac,mem_sdiff,mem_inter,mem_filter,mem_union]
    tauto
  have hb : B = frac q z (U \ M) := by
    ext i
    simp only [A,B,M,frac,mem_sdiff,mem_inter,mem_filter,mem_union]
    tauto
  have hla : A ⊆ M := fun i hi => (mem_sdiff.mp (mem_filter.mp (ha ▸ hi : i ∈ frac q z (M \ L))).1).1
  have hlb : Disjoint B M := by
    rw [hb]
    exact disjoint_left.mpr fun i hi => (mem_sdiff.mp (mem_filter.mp hi).1).2
  exact ⟨fun h => stays hmu hm hu hb (.inl hla) h,
    fun h => stays subset_union_left hl hm ha (.inr hlb) h⟩

structure Parts (r : Finset V → ℕ) (q : ℕ) (z : V → ℕ) (E A B : Finset V) : Prop where
  cover : A ∪ B = frac q z E
  disj : Disjoint A B
  small : A.card ≤ B.card
  drops : B.card < E.card
  first : Zone r q z A
  second : Follows r q z A B

def order (A B : Finset V) := if A.card ≤ B.card then (A,B) else (B,A)

lemma Zone.full (h : Zone r q z E) : frac q z E = E :=
  filter_true_of_mem fun _ hi => h.fractional hi

lemma split_parts (hr : SubCap r) (hz : Feasible r z) (he : Zone r q z E)
    (hw : TightAt r z W) (ha : A = E ∩ W) (hA : A.Nonempty) (hB : (E \ A).Nonempty) :
    Parts r q z E (order A (E \ A)).1 (order A (E \ A)).2 := by
  subst A
  obtain ⟨hab,hba⟩ := he.split hr hz hw
  have hd : Disjoint (E ∩ W) (E \ (E ∩ W)) :=
    disjoint_left.mpr fun _ hi hx => (mem_sdiff.mp hx).2 hi
  have hu := union_sdiff_of_subset (show E ∩ W ⊆ E from inter_subset_left)
  have hc := card_union_of_disjoint hd
  rw [hu] at hc
  have h1 := card_pos.mpr hA
  have h2 := card_pos.mpr hB
  unfold order
  split
  · next h => exact ⟨hu.trans he.full.symm,hd,h,by dsimp; omega,hba.now,hab⟩
  · next h =>
    exact ⟨(union_comm _ _).trans (hu.trans he.full.symm),hd.symm,le_of_not_ge h,
      by dsimp; omega,hab.now,hba⟩

lemma shrink_parts (he : Zone r q z (frac q z E)) (hd : frac q z E ≠ E) :
    Parts r q z E ∅ (frac q z E) := by
  refine ⟨empty_union _,disjoint_empty_left _,Nat.zero_le _,?_,?_,?_⟩
  · exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,hd⟩)
  · obtain ⟨L,_,_,hl,_⟩ := he
    exact ⟨L,L,Subset.rfl,hl,hl,by simp [frac]⟩
  intro y S T h
  have hh : y = z := funext fun i => h.off i (notMem_empty _)
  exact hh.symm ▸ he

end Tight.GridRound
#print axioms Tight.GridRound.split_parts
#print axioms Tight.GridRound.shrink_parts
