import Concentration
import Mathlib.Tactic.FieldSimp

namespace Tight.Blocks
open Finset
variable {S : Type*} [AddGroup S] [Fintype S] [DecidableEq S] {m : ℕ}

def hits (A Q : Finset S) (s : S) : ℕ := (Q.filter (fun x => x + s ∈ A)).card

noncomputable def density (A : Finset S) : ℝ := (A.card : ℝ) / Fintype.card S

def witness (A : Finset S) (ω : Fin m → S) (i : Fin m) : Finset S :=
  univ.filter (fun x => x + ω i ∈ A)

noncomputable def rate (A Q : Finset S) (s : S) : ℝ := (hits A Q s : ℝ) / A.card

noncomputable def part (A : Finset S) (q : Fin m → Finset S) (ω : Fin m → S) : ℝ :=
  (∑ i, (hits A (q i) (ω i) : ℝ)) / ((m : ℝ) * A.card)

noncomputable def visible (q : Fin m → Finset S) : ℝ :=
  (∑ i, ((q i).card : ℝ)) / ((m : ℝ) * Fintype.card S)

/-!
The public blocks are indexed by I. Each contains m replicas of a finite
additive group S. In replica i of each public block, a point x is hidden
when x + ω i belongs to that block's fixed template. For cyclic groups this
is a rotation. No independence across different public blocks is used.
-/

omit [Fintype S] in
theorem hits_le (A Q : Finset S) (s : S) : hits A Q s ≤ A.card := by
  exact card_le_card_of_injOn (fun x => x+s)
    (fun _ hx => (mem_filter.mp hx).2) (fun _ _ _ _ h => add_right_cancel h)

/-- Every shift has exactly the prescribed number of hidden positions. -/
theorem hits_univ (A : Finset S) (s : S) : hits A univ s = A.card := by
  have h := Equiv.sum_comp (Equiv.addRight s) (fun x => if x ∈ A then (1 : ℕ) else 0)
  simpa [hits, sum_boole, filter_mem_eq_inter] using h

theorem hits_partition (A Q : Finset S) (s : S) :
    hits A Q s + hits Aᶜ Q s = Q.card := by
  have h : Q.filter (fun x => x+s ∈ Aᶜ) = Q.filter (fun x => x+s ∉ A) := by
    ext x
    simp
  unfold hits
  rw [h]
  exact card_filter_add_card_filter_not _

/-- Double count pairs (query position, seed) yielding a hit. -/
theorem hits_sum (A Q : Finset S) :
    ∑ s, (hits A Q s : ℝ) = (Q.card : ℝ) * A.card := by
  have h (x : S) : (∑ s, if x+s ∈ A then (1 : ℝ) else 0) = (A.card : ℝ) := by
    have h' := Equiv.sum_comp (Equiv.addLeft x) (fun y => if y ∈ A then (1 : ℝ) else 0)
    simpa [sum_boole, filter_mem_eq_inter] using h'
  calc
    _ = ∑ s, ∑ x ∈ Q, if x+s ∈ A then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro s _
      exact (sum_boole (fun x => x+s ∈ A) Q).symm
    _ = _ := by rw [sum_comm]; simp only [h, sum_const, nsmul_eq_mul]

theorem rate_sum {A : Finset S} (hA : A.Nonempty) (Q : Finset S) :
    ∑ s, rate A Q s = (Q.card : ℝ) := by
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  simp only [rate, div_eq_mul_inv, ← sum_mul, hits_sum]
  rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]

omit [Fintype S] in
theorem rate_bounds {A : Finset S} (hA : A.Nonempty) (Q : Finset S) (s : S) :
    0 ≤ rate A Q s ∧ rate A Q s ≤ 1 := by
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le,
    (div_le_one hpos).mpr (Nat.cast_le.mpr (hits_le _ _ _))⟩

noncomputable def contrast (A Q : Finset S) (s : S) : ℝ :=
  rate A Q s - rate Aᶜ Q s

theorem contrast_sum {A : Finset S} (hA : A.Nonempty) (hC : (Aᶜ).Nonempty)
    (Q : Finset S) : ∑ s, contrast A Q s = 0 := by
  simp only [contrast, sum_sub_distrib, rate_sum hA, rate_sum hC, sub_self]

theorem contrast_abs {A : Finset S} (hA : A.Nonempty) (hC : (Aᶜ).Nonempty)
    (Q : Finset S) (s : S) : |contrast A Q s| ≤ 1 := by
  obtain ⟨hp, hp'⟩ := rate_bounds hA Q s
  obtain ⟨hn, hn'⟩ := rate_bounds hC Q s
  unfold contrast
  rw [abs_le]
  constructor <;> linarith

theorem contrast_average (A : Finset S) (q : Fin m → Finset S) (ω : Fin m → S) :
    (∑ i, contrast A (q i) (ω i)) / (m : ℝ) = part A q ω - part Aᶜ q ω := by
  simp only [contrast, rate, part, sum_sub_distrib, div_eq_mul_inv, ← sum_mul,
    mul_inv_rev]
  ring

variable {I : Type*} [Fintype I]

/-- Fixed-query estimate over all public blocks. A query may be infeasible.
Only agreement for small within-block contrasts is assumed. -/
theorem fixed_query (H : I → Finset S) (Q : I → Fin m → Finset S)
    (hH : ∀ j, (H j).Nonempty) (hC : ∀ j, ((H j)ᶜ).Nonempty)
    (hm : 0 < m) {ζ : ℝ} (hζ : 0 ≤ ζ) (g : (Fin m → S) → ℝ) (f : ℝ)
    (agree : ∀ ω, (∀ j, |part (H j) (Q j) ω - part (H j)ᶜ (Q j) ω| < ζ) → g ω = f) :
    ((univ.filter (fun ω => g ω ≠ f)).card : ℝ) ≤
      (Fintype.card (Fin m → S) : ℝ) * (2 * (Fintype.card I : ℝ) *
        Real.exp (-(ζ^2/2) * m)) := by
  let X := fun j i => contrast (H j) (Q j i)
  have hc := Concentration.many X
    (fun j i => contrast_sum (hH j) (hC j) (Q j i))
    (fun j i s => contrast_abs (hH j) (hC j) (Q j i) s) hζ
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hc
  intro ω hω
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra hx
  apply (mem_filter.mp hω).2
  apply agree
  intro j
  have hsum : |∑ i, X j i (ω i)| < ζ * m := lt_of_not_ge (fun h => hx ⟨j,h⟩)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← contrast_average, abs_div, abs_of_pos hm']
  exact (div_lt_iff₀ hm').mpr hsum


theorem witness_card (A : Finset S) (ω : Fin m → S) (i : Fin m) :
    (witness A ω i).card = A.card := hits_univ A (ω i)

theorem witness_hits (A : Finset S) (ω : Fin m → S) (i : Fin m) :
    hits A (witness A ω i) (ω i) = A.card := by
  rw [← witness_card A ω i]
  simp only [hits, witness, filter_filter, and_self]

theorem part_witness (A : Finset S) (ω : Fin m → S) (hm : 0 < m) (hA : A.Nonempty) :
    part A (witness A ω) ω = 1 := by
  have hp : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [part, witness_hits, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact div_self (mul_pos hm' hp).ne'

theorem part_compl_witness (A : Finset S) (ω : Fin m → S) :
    part Aᶜ (witness A ω) ω = 0 := by
  have h (i : Fin m) : hits Aᶜ (witness A ω i) (ω i) = 0 := by
    have hsum := hits_partition A (witness A ω i) (ω i)
    rw [witness_card, witness_hits] at hsum
    exact Nat.add_left_cancel (hsum.trans (Nat.add_zero _).symm)
  simp [part, h]

theorem visible_witness (A : Finset S) (ω : Fin m → S) (hm : 0 < m) :
    visible (witness A ω) = density A := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [visible, density, witness_card, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_div_mul_left _ _ hm'.ne'

omit [DecidableEq S] in
theorem density_bounds (A : Finset S) : 0 ≤ density A ∧ density A ≤ 1 := by
  have hn : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le,
    (div_le_one hn).mpr (Nat.cast_le.mpr (card_le_univ A))⟩

omit [Fintype S] in
theorem part_bounds (A : Finset S) (q : Fin m → Finset S) (ω : Fin m → S)
    (hm : 0 < m) (hA : A.Nonempty) : 0 ≤ part A q ω ∧ part A q ω ≤ 1 := by
  have hp : (0 : ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr hA)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  unfold part
  refine ⟨div_nonneg (sum_nonneg (fun i _ => Nat.cast_nonneg _)) (mul_pos hm' hp).le,
    (div_le_one (mul_pos hm' hp)).mpr ?_⟩
  calc
    _ ≤ ∑ _i : Fin m, (A.card : ℝ) :=
      sum_le_sum (fun i _ => Nat.cast_le.mpr (hits_le _ _ _))
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [DecidableEq S] in
theorem visible_bounds (q : Fin m → Finset S) (hm : 0 < m) :
    0 ≤ visible q ∧ visible q ≤ 1 := by
  have hp : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  unfold visible
  refine ⟨div_nonneg (sum_nonneg (fun i _ => Nat.cast_nonneg _)) (mul_pos hm' hp).le,
    (div_le_one (mul_pos hm' hp)).mpr ?_⟩
  calc
    _ ≤ ∑ _i : Fin m, (Fintype.card S : ℝ) :=
      sum_le_sum (fun i _ => Nat.cast_le.mpr (card_le_univ _))
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem density_compl (A : Finset S) : density Aᶜ = 1 - density A := by
  have hn : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  unfold density
  apply eq_sub_iff_add_eq.mpr
  rw [← add_div, ← Nat.cast_add, card_compl_add_card, div_self hn.ne']

/-- The reference answer depends only on the publicly observable query counts. -/
theorem visible_eq (A : Finset S) (q : Fin m → Finset S) (ω : Fin m → S)
    (hA : A.Nonempty) (hC : (Aᶜ).Nonempty) :
    visible q = density A * part A q ω + (1-density A) * part Aᶜ q ω := by
  have hc (B : Finset S) (hb : B.Nonempty) :
      density B * part B q ω =
        (∑ i, (hits B (q i) (ω i) : ℝ)) / ((m : ℝ) * Fintype.card S) := by
    have hp : (0 : ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr hb)
    unfold density part
    rw [div_mul_div_comm, mul_comm (Fintype.card S : ℝ), mul_comm (m : ℝ) (B.card : ℝ),
      mul_assoc (B.card : ℝ), mul_div_mul_left _ _ hp.ne']
  rw [← density_compl, hc A hA, hc Aᶜ hC, ← add_div, ← sum_add_distrib]
  unfold visible
  simp only [← Nat.cast_add, hits_partition]

end Tight.Blocks
