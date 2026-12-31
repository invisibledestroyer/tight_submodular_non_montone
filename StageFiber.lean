import StageSlots

namespace Tight.FiniteLP.Stage
open Tight.Packing Finset
variable {I : Type} [DecidableEq I] [Fintype I] (s : Stage) (u : Point I)

def pool := anchor s.optLabel (s.reserve u) (s.sparseSet u)

lemma slot_bound (i : I) : (s.slots u i:ℝ) ≤ s.M*u.real i := by
  have hx : (0:ℝ) ≤ u.real i := by unfold Point.real; exact_mod_cast u.lo i
  unfold slots
  split
  · rename_i hd
    rw [(s.slot_eq _).1]
    exact mul_le_mul_of_nonneg_left (by unfold Point.real; exact_mod_cast
      (s.bounds hd (u.hi i)).1) (Nat.cast_nonneg _)
  rw [Nat.cast_zero]
  exact mul_nonneg (Nat.cast_nonneg _) hx

lemma weight_nn (z : s.Label I) : 0 ≤ s.weight u z := by
  rcases z with ⟨i,_|j⟩
  · exact mul_nonneg (Nat.cast_nonneg _) (show (0:ℝ) ≤ u.x i by exact_mod_cast u.lo i)
  exact zero_le_one

lemma optional_le (i : I) (hi : i ∈ s.sparseSet u) : s.weight u (s.optLabel i) ≤ 1 := by
  have hs : u.x i ≤ 1/(s.M:ℚ) := (mem_filter.mp hi).2
  have h := (le_div_iff₀ s.Mq).mp hs
  rw [mul_comm] at h
  change (s.M:ℝ)*(u.x i:ℝ) ≤ 1
  exact_mod_cast h

lemma in_pool (i : I) (b : Option (Fin s.M)) :
    (i,b) ∈ s.pool u ↔ (i,b) ∈ s.bundle u i ∨ b = none ∧ s.sparse (u.x i) := by
  simp [pool,anchor,mem_reserve,mem_bundle,optLabel,sparseSet,eq_comm,and_comm,and_left_comm]

lemma fiber_bound {Z : Finset (s.Label I)} (hz : Z ⊆ s.pool u) (i : I) :
    (∑ z ∈ Z.filter (fun z => z.1 = i), s.weight u z) ≤ s.M*u.real i := by
  by_cases hs : s.sparse (u.x i)
  · have he : Z.filter (fun z => z.1 = i) ⊆ {(i,none)} := by
      rintro ⟨j,b⟩ hj
      obtain ⟨h,rfl⟩ := mem_filter.mp hj
      have hm := (s.in_pool u j b).mp (hz h)
      simpa [mem_bundle,slots,s.exclusive hs,hs] using hm
    refine (sum_le_sum_of_subset_of_nonneg he (fun z _ _ => s.weight_nn u z)).trans_eq ?_
    rw [sum_singleton]
    rfl
  have he : Z.filter (fun z => z.1 = i) ⊆ s.bundle u i := by
    rintro ⟨j,b⟩ hj
    obtain ⟨h,rfl⟩ := mem_filter.mp hj
    exact ((s.in_pool u j b).mp (hz h)).resolve_right (fun h' => hs h'.2)
  exact (sum_le_sum_of_subset_of_nonneg he (fun z _ _ => s.weight_nn u z)).trans
    ((s.bundle_mass u i).le.trans (s.slot_bound u i))

lemma pool_bound {P : Finset I → Prop} {test : Finset I → Bool}
    (ht : ∀ Y, test Y = true ↔ P Y) (hx : Fits P u.real)
    (Z : Finset (s.Label I)) (hz : Z ⊆ s.pool u) :
    (∑ z ∈ Z, s.weight u z) ≤ (Fintype.card (Fin s.M):ℝ) *
        rank (singleTest Prod.fst test) Z := by
  rw [single_rank _ ht,Fintype.card_fin]
  rw [← sum_fiberwise_of_maps_to (fun z => mem_image_of_mem Prod.fst)]
  refine (sum_le_sum (fun i _ => s.fiber_bound u hz i)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (fits_rank ht hx _) (Nat.cast_nonneg _)

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.pool_bound
