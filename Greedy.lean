import Outer

/-! Linear optimization by independent-set greedy. At a threshold r, the
number of comparator elements above r cannot exceed the current greedy
cardinality once every such element has been processed. -/
noncomputable section
namespace Tight.Greedy
open Finset Outer
open scoped Classical
variable {n : ℕ}
abbrev Sub (n : ℕ) := Finset (Fin n)

structure Mat (n : ℕ) where
  ind : Sub n → Prop
  empty : ind ∅
  down : ∀ {a b}, a ⊆ b → ind b → ind a
  aug : ∀ {a b}, ind a → ind b → a.card < b.card → ∃ i ∈ b, i ∉ a ∧ ind (insert i a)

variable (M : Mat n) (w : Vec n)

def scan (a : Sub n) : List (Fin n) → Sub n
  | [] => a
  | i :: xs => scan (if M.ind (insert i a) then insert i a else a) xs

def order := (univ.filter (fun i => 0 < w i)).toList.mergeSort
  (fun i j => decide (w j ≤ w i))

def best := scan M ∅ (order w)

def capped (b : Sub n) (t : ℝ) := ∑ i ∈ b, min (w i) t

lemma compare {a b : Sub n} (ha : M.ind a) (hb : M.ind b) {r t : ℝ} (hr : r ≤ t)
    (sat : ∀ i, i ∉ a → M.ind (insert i a) → w i ≤ r) :
    capped w b t ≤ capped w b r + a.card * (t-r) := by
  let s := b.filter (fun i => r < w i)
  have hs : s.card ≤ a.card := by
    by_contra! h
    obtain ⟨i,hi,hn,he⟩ := M.aug ha (M.down (filter_subset _ _) hb) h
    exact (mem_filter.mp hi).2.not_ge (sat i hn he)
  have hu : capped w b t ≤ capped w b r + ∑ i ∈ b, if r < w i then t-r else 0 := by
    unfold capped
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split
    · rename_i h
      rw [min_eq_right h.le]
      linarith only [min_le_right (w i) t]
    · rename_i h
      rw [min_eq_left (le_of_not_gt h), add_zero]
      exact min_le_left _ _
  rw [← sum_filter, sum_const, nsmul_eq_mul] at hu
  exact hu.trans (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs)
    (sub_nonneg.mpr hr)) _)

lemma scan_spec (xs : List (Fin n)) (b : Sub n) (hb : M.ind b)
    (hs : xs.Pairwise fun i j => w j ≤ w i)
    (hp : ∀ i ∈ xs, 0 < w i)
    (a : Sub n) (ha : M.ind a)
    (cover : ∀ i, i ∉ a → M.ind (insert i a) → 0 < w i → i ∈ xs)
    (t : ℝ) (ht : 0 ≤ t) (ht' : ∀ i ∈ xs, w i ≤ t) :
    M.ind (scan M a xs) ∧
    capped w b t + ∑ i ∈ a, w i ≤ (∑ i ∈ scan M a xs, w i) + a.card * t := by
  induction xs generalizing a t with
  | nil =>
    have h := compare M w ha hb ht (fun i hn he =>
      le_of_not_gt fun hi => List.not_mem_nil (cover i hn he hi))
    have h₀ : capped w b 0 ≤ 0 := sum_nonpos fun i _ => min_le_right _ _
    rw [scan]
    exact ⟨ha, by linarith only [h,h₀]⟩
  | cons i xs ih =>
    obtain ⟨hs₁,hs₂⟩ := List.pairwise_cons.mp hs
    have hpos := hp i List.mem_cons_self
    have h := compare M w ha hb (ht' i List.mem_cons_self) (by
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

theorem optimal (b : Sub n) (hb : M.ind b) :
    M.ind (best M w) ∧ ∑ i ∈ b, w i ≤ ∑ i ∈ best M w, w i := by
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
  have eq : capped w b t = ∑ i ∈ b, w i := sum_congr rfl fun i _ => min_eq_left (ht i)
  have h := scan_spec M w _ b hb hs (fun i hi => (he i).mp hi) ∅ M.empty
    (fun i _ _ => (he i).mpr) t (sum_nonneg fun _ _ => abs_nonneg _) (fun i _ => ht i)
  simpa [best,eq] using h

def vertex (a : Sub n) : Vec n := fun i => if i ∈ a then 1 else 0

/-- The convex hull as the least set closed under binary convex mixtures. -/
inductive Hull : Vec n → Prop where
  | point {a : Sub n} (ha : M.ind a) : Hull (vertex a)
  | mix {x y : Vec n} {t : ℝ} (hx : Hull x) (hy : Hull y)
      (ht : 0 ≤ t) (ht' : t ≤ 1) : Hull (Outer.mix x y t)

lemma cube {x : Vec n} (hx : Hull M x) (i : Fin n) : 0 ≤ x i ∧ x i ≤ 1 := by
  induction hx with
  | point => unfold vertex; split <;> norm_num
  | @mix x y t _ _ ht ht' h₁ h₂ =>
    unfold Outer.mix
    have ha := sub_nonneg.mpr ht'
    constructor
    · linarith only [mul_nonneg ha h₁.1, mul_nonneg ht h₂.1]
    · linarith only [mul_le_mul_of_nonneg_left h₁.2 ha, mul_le_mul_of_nonneg_left h₂.2 ht]

lemma vertex_gap (a : Sub n) (x : Vec n) :
    gap w (vertex a) x = (∑ i ∈ a, w i) - ∑ i, w i * x i := by
  simp only [gap,vertex,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

theorem hull_optimal (x y : Vec n) (hy : Hull M y) :
    gap w y x ≤ gap w (vertex (best M w)) x := by
  induction hy with
  | point ha =>
    rw [vertex_gap,vertex_gap]
    exact sub_le_sub (optimal M w _ ha).2 le_rfl
  | @mix y z t _ _ ht ht' h₁ h₂ =>
    have he : gap w (Outer.mix y z t) x = (1-t)*gap w y x + t*gap w z x := by
      simp only [gap, Outer.mix, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left h₂ ht]

/-- The region used by approximate projection, with a greedy linear oracle. -/
def region : Region n where
  mem := Hull M
  start := by simpa [vertex, Pi.zero_def] using Hull.point (M := M) M.empty
  cube _ := cube M
  convex _ _ hx hy _ ht ht' := Hull.mix hx hy ht ht'
  best u := vertex (best M u)
  valid u := Hull.point (optimal M u ∅ M.empty).1
  optimal u := hull_optimal M u

end Tight.Greedy
