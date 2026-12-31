import DetRoundProg

/-! Width obstruction for this layer-by-layer implementation. A later
empty layer keeps every previously copied coordinate fractional. This is
not an obstruction to a different walk using maximal feasible transfers. -/
namespace Tight.DetRound.Width
open Finset Sampling Packing

variable {I : Type} [Fintype I] [DecidableEq I]

def layers (I : Type) [Fintype I] : Mixture I :=
  [(1/3,univ),(1/3,∅),(1/3,∅)]

def massB (x : Bool) : ℚ := if x then 1/3 else 2/3
def outcome (I : Type) [Fintype I] (x : Bool) : Finset I := if x then univ else ∅

theorem associated : Associated (fun x => (massB x:ℝ)) (outcome I) := by
  have ht : ∑ x, (massB x:ℝ) = 1 := by norm_num [massB,Fintype.sum_bool]
  have hp (x) : 0 ≤ (massB x:ℝ) := by cases x <;> norm_num [massB]
  have hm : Monotone (outcome I) := by
    intro x y h
    cases x <;> cases y <;> simp [outcome]
    exact ((by decide : ¬ true ≤ false) h).elim
  exact (ordered hp ht).map hm

theorem matched (i : I) : margQ massB (outcome I) i = coord (layers I) i := by
  simp [margQ,massB,outcome,layers,coord]

lemma refine_eq (l : List I) : refineMix (margQ massB (outcome I)) l (layers I) = layers I := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [refineMix,matched,sub_self]
    have he : removeMass i (layers I) 0 = layers I := by simp [layers,removeMass]
    rw [he,ih]

lemma width (l : List I) (hl : Full l) (cmp : Comparator I)
    (hcmp : ∀ S X Y, cmp S X Y = true) (k n : ℕ) (B S : Finset I)
    (hB : univ ≠ B) (hs : B ⊆ S) (hn : (diff univ B).card ≤ n)
    (hc : WalkCap (fun _ => true) cmp l [(1/3,∅)] (1/3) (1/3) k n univ B S) :
    Fintype.card I ≤ k := by
  induction n generalizing B S with
  | zero => exact (hB (diff_zero (Nat.eq_zero_of_le_zero hn))).elim
  | succ n ih =>
    have ha : ∃ i, l.find? (fun i => decide (i ∈ (univ : Finset I) ∧ i ∉ B)) = some i := by
      cases h : l.find? (fun i => decide (i ∈ (univ : Finset I) ∧ i ∉ B)) with
      | some i => exact ⟨i,rfl⟩
      | none =>
        exfalso
        apply hB
        apply Subset.antisymm _ (subset_univ _)
        intro i hi
        by_contra hi'
        exact (List.find?_eq_none.mp h i (hl.2 i)) (decide_eq_true ⟨hi,hi'⟩)
    obtain ⟨i,hi⟩ := ha
    have hiB : i ∉ B := by
      have h := List.find?_some hi
      simpa using h
    have hp : proposal (fun _ => true) l univ B = (univ.erase i,insert i B) := by
      rw [proposal,hi]
      rfl
    let T := mark S univ B (univ.erase i) (insert i B)
    have hsub : insert i B ⊆ T := by
      apply insert_subset
      · exact mem_union_right _ (mem_union_right _ ((mem_diff _).mpr (by simp [hiB])))
      exact hs.trans subset_union_left
    rw [WalkCap,if_neg hB,hp] at hc
    simp only [hcmp,↓reduceIte] at hc
    by_cases hh : univ = insert i B
    · have ht := hc.2.1
      have he : T = univ := Subset.antisymm (subset_univ _) (hh.symm ▸ hsub)
      change (active T [(1/3,univ),(1/3,insert i B),(1/3,∅)]).card ≤ k at ht
      rw [he,← hh] at ht
      norm_num [active,coord] at ht
      exact ht
    have hd : Change univ B (univ.erase i) (insert i B) := .drop i (mem_univ _) hiB
    exact ih _ _ hh hsub (Nat.le_of_lt_succ (hd.right.trans_le hn)) hc.2.2

theorem full_width (l : List I) (hl : Full l) (rel : ℝ → ℝ → Bool)
    (hle : ∀ x y, rel x y = true ↔ x ≤ y) {k : ℕ}
    (hc : Cap (fun _ => true) (DetRound.compare rel massB (outcome I) l (fun _ => 1))
      l k (refineMix (margQ massB (outcome I)) l (layers I))) :
    Fintype.card I ≤ k := by
  rw [refine_eq,layers,Cap,FoldCap] at hc
  by_cases he : (univ : Finset I) = ∅
  · rw [← card_univ,he,card_empty]
    exact Nat.zero_le _
  refine width l hl _ ?_ k l.length ∅ ∅ he Subset.rfl (diff_bound hl.2 _ _) hc.1
  intro S X Y
  rw [DetRound.compare,hle,evaluate_eq,evaluate_eq]
  simp only [score,draw_const,le_refl]

end Tight.DetRound.Width
#print axioms Tight.DetRound.Width.associated
#print axioms Tight.DetRound.Width.full_width
