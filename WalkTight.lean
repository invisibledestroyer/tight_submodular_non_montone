import WalkBase

/-! Integer slacks give a one-step test for membership in the smallest
tight set through a coordinate. Only donors from the active set are tested. -/
namespace Tight.GridRound
open Finset
variable {V : Type} [DecidableEq V] {r : Finset V → ℕ} {z : V → ℕ}
    {A B E : Finset V} {i j : V}

lemma tight_both (hr : SubCap r) (hz : Feasible r z)
    (hA : TightAt r z A) (hB : TightAt r z B) :
    TightAt r z (A ∪ B) ∧ TightAt r z (A ∩ B) := by
  have h := hr A B
  unfold TightAt at *
  rw [← hA,← hB,← sum_union_inter] at h
  have hu := hz (A ∪ B)
  have hi := hz (A ∩ B)
  omega

lemma tight_inter (hr : SubCap r) (hz : Feasible r z)
    (hA : TightAt r z A) (hB : TightAt r z B) : TightAt r z (A ∩ B) :=
  (tight_both hr hz hA hB).2

lemma tight_union (hr : SubCap r) (hz : Feasible r z)
    (hA : TightAt r z A) (hB : TightAt r z B) : TightAt r z (A ∪ B) :=
  (tight_both hr hz hA hB).1

theorem transfer_iff (hz : Feasible r z) (_hij : i ≠ j) (hj : 0 < z j) :
    Feasible r (move z i j 1) ↔ ∀ A, TightAt r z A → i ∈ A → j ∈ A := by
  have h (A : Finset V) := mass_move (z := z) (i := i) (j := j) (t := 1) hj A
  constructor
  · intro hm A hA hi
    by_contra hn
    have he := h A
    rw [if_pos hi,if_neg hn] at he
    unfold TightAt at hA
    have := hm A
    omega
  intro ht A
  have he := h A
  have hu := hz A
  by_cases hi : i ∈ A
  · rw [if_pos hi] at he
    by_cases hd : j ∈ A
    · rw [if_pos hd] at he
      omega
    have hne : (∑ x ∈ A, z x) ≠ r A := fun ha => hd (ht A ha hi)
    omega
  rw [if_neg hi] at he
  omega

theorem blocked_iff (hz : Feasible r z) (hij : i ≠ j) (hj : 0 < z j) :
    ¬ Feasible r (move z i j 1) ↔ ∃ A, TightAt r z A ∧ i ∈ A ∧ j ∉ A := by
  simp only [transfer_iff hz hij hj,not_forall]
  exact ⟨fun ⟨A,ha,hi,hn⟩ => ⟨A,ha,hi,hn⟩,fun ⟨A,ha,hi,hn⟩ => ⟨A,ha,hi,hn⟩⟩

def findTight (test : (V → ℕ) → Bool) (z : V → ℕ) (E : Finset V) (i : V) :=
  E.filter (fun j => decide (j = i) || test (move z i j 1))

lemma mem_findTight {test : (V → ℕ) → Bool} :
    j ∈ findTight test z E i ↔ j ∈ E ∧ (j = i ∨ test (move z i j 1) = true) := by
  simp [findTight]

variable [Fintype V] {test : (V → ℕ) → Bool}

theorem smallest_tight (hr : SubCap r) (hz : Feasible r z)
    (htop : TightAt r z univ) (i : V) :
    ∃ A, TightAt r z A ∧ i ∈ A ∧ ∀ B, TightAt r z B → i ∈ B → A ⊆ B := by
  classical
  let D := univ.powerset.filter fun A => TightAt r z A ∧ i ∈ A
  have hm (A : Finset V) : A ∈ D ↔ TightAt r z A ∧ i ∈ A := by simp [D]
  obtain ⟨A,hA,hle⟩ := exists_min_image D card ⟨univ,(hm _).mpr ⟨htop,mem_univ i⟩⟩
  obtain ⟨ha,hi⟩ := (hm _).mp hA
  refine ⟨A,ha,hi,?_⟩
  intro B hb hi'
  have hc := hle (A ∩ B) ((hm _).mpr ⟨tight_inter hr hz ha hb,mem_inter.mpr ⟨hi,hi'⟩⟩)
  exact (inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left hc))

theorem findTight_eq (hr : SubCap r) (hz : Feasible r z) (htop : TightAt r z univ)
    (hE : ∀ j ∈ E, 0 < z j)
    (ht : ∀ j ∈ E, test (move z i j 1) = true ↔ Feasible r (move z i j 1)) :
    ∃ A, TightAt r z A ∧ i ∈ A ∧ findTight test z E i = E ∩ A ∧
      ∀ B, TightAt r z B → i ∈ B → A ⊆ B := by
  obtain ⟨A,ha,hi,hmin⟩ := smallest_tight hr hz htop i
  refine ⟨A,ha,hi,?_,hmin⟩
  ext j
  rw [mem_findTight,mem_inter]
  by_cases hj : j ∈ E
  · by_cases he : j = i
    · simp [he,hi]
    rw [ht j hj,transfer_iff hz (Ne.symm he) (hE j hj),or_iff_right he]
    exact and_congr_right fun _ => ⟨fun h => h A ha hi,fun h B hb h' => hmin B hb h' h⟩
  simp [hj]

theorem findTight_spec (hr : SubCap r) (hz : Feasible r z) (htop : TightAt r z univ)
    (hE : ∀ j ∈ E, 0 < z j)
    (ht : ∀ j ∈ E, test (move z i j 1) = true ↔ Feasible r (move z i j 1)) (_hi : i ∈ E) :
    ∃ A, TightAt r z A ∧ i ∈ A ∧ findTight test z E i = E ∩ A := by
  obtain ⟨A,ha,hi,he,_⟩ := findTight_eq hr hz htop hE ht
  exact ⟨A,ha,hi,he⟩

end Tight.GridRound
#print axioms Tight.GridRound.tight_both
#print axioms Tight.GridRound.blocked_iff
#print axioms Tight.GridRound.findTight_eq
#print axioms Tight.GridRound.findTight_spec
