import StageHull

/-! Fractional comparison for the residual matroid in (6.10).
    A threshold set has mass at most the rank provided by Fits. -/
noncomputable section
namespace Tight.Packing
open Finset Tight.Greedy Tight.Outer
open scoped Classical

variable {n : ℕ} (M : Mat n) (w x : Vec n)

private def mass (w x : Vec n) (t : ℝ) := ∑ i, min (w i) t * x i

private lemma step (hx : Fits M.ind x) (h0 : ∀ i, 0 ≤ x i)
    {a : Sub n} (ha : M.ind a) {r t : ℝ} (hr : r ≤ t)
    (sat : ∀ i, i ∉ a → M.ind (insert i a) → w i ≤ r) :
    mass w x t ≤ mass w x r + a.card * (t-r) := by
  obtain ⟨B,hB,hp,hv⟩ := hx (univ.filter (fun i => r < w i))
  have hs : B.card ≤ a.card := by
    by_contra! h
    obtain ⟨i,hi,hn,he⟩ := M.aug ha hp h
    exact (mem_filter.mp (hB hi)).2.not_ge (sat i hn he)
  have hm := hv.trans (Nat.cast_le.mpr hs)
  apply le_trans _ (add_le_add_right
    (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hr)) (mass w x r))
  unfold mass
  rw [sum_mul, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  · rename_i h
    rw [min_eq_right h.le, mul_comm (x i), ← add_mul, add_sub_cancel]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (h0 i)
  · rename_i h
    rw [min_eq_left (le_of_not_gt h), add_zero]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (h0 i)

private lemma mass_scan (xs : List (Fin n)) (hx : Fits M.ind x) (h0 : ∀ i, 0 ≤ x i)
    (hs : xs.Pairwise fun i j => w j ≤ w i)
    (hp : ∀ i ∈ xs, 0 < w i)
    (a : Sub n) (ha : M.ind a)
    (cover : ∀ i, i ∉ a → M.ind (insert i a) → 0 < w i → i ∈ xs)
    (t : ℝ) (ht : 0 ≤ t) (ht' : ∀ i ∈ xs, w i ≤ t) :
    M.ind (scan M a xs) ∧
    mass w x t + ∑ i ∈ a, w i ≤ (∑ i ∈ scan M a xs, w i) + a.card * t := by
  induction xs generalizing a t with
  | nil =>
    have h := step M w x hx h0 ha ht (fun i hn he =>
      le_of_not_gt fun hi => List.not_mem_nil (cover i hn he hi))
    have h₀ : mass w x 0 ≤ 0 := sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (h0 i)
    rw [scan]
    exact ⟨ha, by linarith only [h,h₀]⟩
  | cons i xs ih =>
    obtain ⟨hs₁,hs₂⟩ := List.pairwise_cons.mp hs
    have hpos := hp i List.mem_cons_self
    have h := step M w x hx h0 ha (ht' i List.mem_cons_self) (by
      intro j hn he
      by_contra! hl
      rcases List.mem_cons.mp (cover j hn he (hpos.trans hl)) with rfl | hj
      · exact lt_irrefl _ hl
      · exact hl.not_ge (hs₁ j hj))
    have aux := ih hs₂ (fun j hj => hp j (List.mem_cons_of_mem _ hj))
    rw [scan]
    split
    · rename_i he
      have hc : ∀ j, j ∉ insert i a → M.ind (insert j (insert i a)) → 0 < w j → j ∈ xs := by
        intro j hn he' hj
        simp only [mem_insert,not_or] at hn
        exact (List.mem_cons.mp (cover j hn.2
          (M.down (insert_subset_insert j (subset_insert _ _)) he') hj)).resolve_left hn.1
      obtain ⟨hw,hw'⟩ := aux _ he hc _ hpos.le hs₁
      refine ⟨hw,?_⟩
      by_cases hi : i ∈ a
      · rw [insert_eq_of_mem hi] at hw' ⊢
        linarith only [h,hw']
      · rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at hw'
        linarith only [h,hw']
    · rename_i he
      have hc : ∀ j, j ∉ a → M.ind (insert j a) → 0 < w j → j ∈ xs := by
        intro j hn he' hj
        exact (List.mem_cons.mp (cover j hn he' hj)).resolve_left (by rintro rfl; contradiction)
      obtain ⟨hw,hw'⟩ := aux _ ha hc _ hpos.le hs₁
      exact ⟨hw, by linarith only [h,hw']⟩

theorem greedy_weight (hx : Fits M.ind x) (h0 : ∀ i, 0 ≤ x i) :
    M.ind (best M w) ∧ ∑ i, w i * x i ≤ ∑ i ∈ best M w, w i := by
  let le := fun i j => decide (w j ≤ w i)
  have htr (i j k : Fin n) (h : le i j = true) (h' : le j k = true) : le i k = true := by
    simp [le] at *
    exact h'.trans h
  have htot (i j : Fin n) : (le i j || le j i) = true := by
    simpa [le] using le_total (w j) (w i)
  have hs : (order w).Pairwise fun i j => w j ≤ w i := by
    simpa [le,order] using List.pairwise_mergeSort (le := le) htr htot
      (univ.filter (fun i => 0 < w i)).toList
  have he (i) : i ∈ order w ↔ 0 < w i := by simp [order]
  let t := ∑ i, |w i|
  have ht (i : Fin n) : w i ≤ t :=
    (le_abs_self _).trans (single_le_sum (f := fun j => |w j|)
      (fun _ _ => abs_nonneg _) (mem_univ i))
  have eq : mass w x t = ∑ i, w i * x i := sum_congr rfl fun i _ => by rw [min_eq_left (ht i)]
  have h := mass_scan M w x _ hx h0 hs (fun i hi => (he i).mp hi) ∅ M.empty
    (fun i _ _ => (he i).mpr) t (sum_nonneg fun _ _ => abs_nonneg _) (fun i _ => ht i)
  simpa [best,eq] using h


end Tight.Packing

namespace Tight.FiniteLP.Stage
open Finset Tight.Greedy Tight.Packing
variable {n : ℕ} (s : Stage) (u : Point (Fin n)) (M : Mat n)
    {test : Greedy.Sub n → Bool} (ht : ∀ Y, test Y = true ↔ M.ind Y)
    (hx : Hull M u.real)

include ht hx in
/-- Simultaneous comparison against the positive part and the signed direction.
The set J is an independent set of maximum cardinality in the residual matroid. -/
theorem residual_weight (p : Fin n → ℝ) :
    ∃ J, s.res u M.ind J ∧
      (∀ A, s.res u M.ind A → A.card ≤ J.card) ∧
      (∀ A, s.res u M.ind A → (∑ i ∈ A, max (p i) 0) ≤ ∑ i ∈ J, max (p i) 0) ∧
      (∑ i ∈ s.sparseSet u, (s.M:ℝ) * u.real i * p i) ≤
        (∑ i ∈ s.sparseSet u, (s.M:ℝ) * u.real i * max (p i) 0) ∧
      (∑ i ∈ s.sparseSet u, (s.M:ℝ) * u.real i * max (p i) 0) ≤
        ∑ i ∈ J.filter (fun j => 0 < p j), p i := by
  classical
  obtain ⟨N,hfit,_⟩ := s.residual_of_hull u M ht hx
  let R : Mat n := ⟨s.res u M.ind,N.empty,N.down,N.aug⟩
  let w := fun i => max (p i) 0
  have nn (i) : 0 ≤ (s.M:ℝ) * u.real i :=
    mul_nonneg (Nat.cast_nonneg _) (cube M hx i).1
  have h0 (i) : 0 ≤ s.scaled u i := by
    unfold scaled
    split
    · exact nn i
    · exact le_rfl
  obtain ⟨hb,hw⟩ := greedy_weight R w _ hfit h0
  let family := (univ : Finset (Finset (Fin n))).filter R.ind
  obtain ⟨B,hB,hmax⟩ := exists_max_image family card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,R.empty⟩⟩
  have hsize (A) (hA : R.ind A) : A.card ≤ B.card :=
    hmax A (mem_filter.mpr ⟨mem_univ _,hA⟩)
  have hBind : R.ind B := (mem_filter.mp hB).2
  obtain ⟨J,hJ,hs,_,he⟩ := N.extend hb hBind (hsize _ hb)
  have hsum : (∑ i ∈ best R w, w i) ≤ ∑ i ∈ J, w i :=
    sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => le_max_right _ _)
  refine ⟨J,hJ,fun A hA => (hsize A hA).trans_eq he.symm,
    fun A hA => (optimal R w A hA).2.trans hsum,?_,?_⟩
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (nn i)
  · have eq : (∑ i, w i * s.scaled u i) =
        ∑ i ∈ s.sparseSet u, (s.M:ℝ) * u.real i * max (p i) 0 := by
      simp only [scaled, mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
      exact sum_congr rfl fun i _ => mul_comm _ _
    rw [← eq, sum_filter]
    apply (hw.trans hsum).trans
    apply sum_le_sum
    intro i _
    dsimp [w]
    split
    · rename_i hi
      exact (max_eq_left hi.le).le
    · rename_i hi
      exact (max_eq_right (le_of_not_gt hi)).le

end Tight.FiniteLP.Stage
#print axioms Tight.Packing.greedy_weight
#print axioms Tight.FiniteLP.Stage.residual_weight
