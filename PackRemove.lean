import PackMixture

/-! A coordinate reduction can split at most one atom of a rational mixture.
The other atoms lose the element completely or stay unchanged. -/
namespace Tight.Packing
open Finset
variable {I : Type} [DecidableEq I] {P : Finset I → Prop}

def removeMass (i : I) : Mixture I → ℚ → Mixture I
  | [], _ => []
  | (a,A)::L, d =>
    if i ∈ A then
      if d ≤ 0 then (a,A)::L else
      if d < a then (a-d,A)::(d,A.erase i)::L
      else (a,A.erase i)::removeMass i L (d-a)
    else (a,A)::removeMass i L d

lemma remove_spec (M : Independent P) (i : I) {L : Mixture I} {d : ℚ}
    (h : Valid P L) (hd : 0 ≤ d) (hu : d ≤ coord L i) :
    Valid P (removeMass i L d) ∧ total (removeMass i L d) = total L ∧
    (removeMass i L d).length ≤ L.length + 1 ∧
    ∀ j, coord (removeMass i L d) j = coord L j - (if j = i then d else 0) := by
  induction L generalizing d with
  | nil =>
    have he := le_antisymm hu hd
    subst d
    simp [removeMass,Valid,coord]
  | cons z L ih =>
    rcases z with ⟨a,A⟩
    obtain ⟨ha,hA,hL⟩ := valid_cons.mp h
    rw [removeMass]
    by_cases hi : i ∈ A
    · rw [if_pos hi]
      rw [coord,if_pos hi] at hu
      have her := M.down (erase_subset i A) hA
      by_cases hn : d ≤ 0
      · rw [if_pos hn,le_antisymm hn hd]
        simp [valid_cons,ha,hA,hL]
      rw [if_neg hn]
      by_cases hlt : d < a
      · rw [if_pos hlt]
        refine ⟨valid_cons.mpr ⟨sub_pos.mpr hlt,hA,
          valid_cons.mpr ⟨lt_of_not_ge hn,her,hL⟩⟩,?_,by simp,?_⟩
        · rw [total,total,total]; ring
        intro j
        by_cases hj : j = i
        · subst j
          simp [coord,hi]
          <;> ring
        by_cases hj' : j ∈ A <;> simp [coord,hj,hj'] <;> ring
      rw [if_neg hlt]
      obtain ⟨hv,ht,hl,he⟩ := ih hL (sub_nonneg.mpr (le_of_not_gt hlt)) (by linarith only [hu])
      refine ⟨valid_cons.mpr ⟨ha,her,hv⟩,by rw [total,total,ht],by simp; omega,?_⟩
      intro j
      by_cases hj : j = i
      · subst j
        simp [coord,hi,he]
        <;> ring
      simp [coord,hj,he]
    rw [if_neg hi]
    rw [coord,if_neg hi,zero_add] at hu
    obtain ⟨hv,ht,hl,he⟩ := ih hL hd hu
    refine ⟨valid_cons.mpr ⟨ha,hA,hv⟩,by rw [total,total,ht],by simp; omega,?_⟩
    intro j
    rw [coord,coord,he]
    ring

end Tight.Packing
#print axioms Tight.Packing.remove_spec
