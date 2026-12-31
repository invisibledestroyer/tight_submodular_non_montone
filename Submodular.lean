import Blocks
import Mathlib.Tactic.Linarith

/-!
# From continuous diminishing returns to the two finite oracles

A query is a subset of the disjoint union of all blocks and replicas,
encoded by its slices. Thus joins and meets are unions and intersections
in each slice. The public and hidden coordinate maps both satisfy the
modular identity, even on infeasible queries and for every fixed shift.
-/

namespace Tight.Submodular

open Tight.Blocks

/-- Simultaneous nonnegative increments in the unit box. The type E can
be a real vector or a pair of real vectors, with the coordinatewise order. -/
def DR {E : Type*} [Add E] [LE E] [Zero E] [One E] (J : E → ℝ) : Prop :=
  ∀ x y h : E, 0 ≤ x → x ≤ y → 0 ≤ h → y + h ≤ 1 →
    J (y + h) - J y ≤ J (x + h) - J x

/-- The lattice form, applied below to the full finite query lattice. -/
def IsSubmodular {Q : Type*} [Lattice Q] (f : Q → ℝ) : Prop :=
  ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y

/-- Adding the part of y outside x contributes exactly the same vector
increment to x ∩ y and to x. Diminishing returns compares these two gains. -/
theorem pullback {Q E : Type*} [Lattice Q] [AddCommGroup E] [PartialOrder E] [One E]
    (J : E → ℝ) (hJ : DR J) (v : Q → E)
    (hsub : ∀ a b : E, a ≤ b → 0 ≤ b - a)
    (hb : ∀ x, 0 ≤ v x ∧ v x ≤ 1)
    (hmono : Monotone v)
    (hmod : ∀ x y, v (x ⊔ y) + v (x ⊓ y) = v x + v y) :
    IsSubmodular (fun x => J (v x)) := by
  intro x y
  have heq : v x + (v y - v (x ⊓ y)) = v (x ⊔ y) := by
    rw [← add_sub_assoc, ← hmod, add_sub_cancel_right]
  have h := hJ (v (x ⊓ y)) (v x) (v y - v (x ⊓ y))
    (hb _).1 (hmono inf_le_left) (hsub _ _ (hmono inf_le_right))
    (by rw [heq]; exact (hb _).2)
  rw [heq, add_sub_cancel] at h
  linarith only [h]

variable {I S : Type*} [AddGroup S] [Fintype S] [DecidableEq S] {m : ℕ}

omit [DecidableEq S] in
/-- Clearing the common denominator gives the usual integer capacity of
one block of the partition matroid. -/
theorem visible_le_density_iff (A : Finset S) (q : Fin m → Finset S) (hm : 0 < m) :
    visible q ≤ density A ↔ ∑ i, (q i).card ≤ m * A.card := by
  have hS : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  unfold visible density
  rw [← mul_div_mul_left (A.card : ℝ) (Fintype.card S : ℝ) hm'.ne',
    div_le_div_iff_of_pos_right (mul_pos hm' hS)]
  exact_mod_cast Iff.rfl

omit [DecidableEq S] in
/-- The public feasibility predicate simultaneously imposes one
capacity constraint per block, independently of every hidden shift. -/
theorem feasible_iff (H : I → Finset S) (q : I → Fin m → Finset S) (hm : 0 < m) :
    (∀ j, visible (q j) ≤ density (H j)) ↔
      ∀ j, ∑ i, (q j i).card ≤ m * (H j).card :=
  forall_congr' (fun j => visible_le_density_iff (H j) (q j) hm)

omit [AddGroup S] [DecidableEq S] in
theorem visible_mono : Monotone (visible (m := m) (S := S)) := by
  intro x y h
  unfold visible
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun i _ => Nat.cast_le.mpr (Finset.card_le_card (h i))))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

omit [AddGroup S] in
theorem visible_modular (x y : Fin m → Finset S) :
    visible (x ⊔ y) + visible (x ⊓ y) = visible x + visible y := by
  unfold visible
  rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast Finset.card_union_add_card_inter (x i) (y i)

omit [Fintype S] in
theorem part_mono (A : Finset S) (ω : Fin m → S) :
    Monotone (fun x => part A x ω) := by
  intro x y h
  unfold part hits
  apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact Finset.sum_le_sum (fun i _ => Nat.cast_le.mpr
    (Finset.card_le_card (Finset.filter_subset_filter _ (h i))))

omit [Fintype S] in
theorem part_modular (A : Finset S) (ω : Fin m → S) (x y : Fin m → Finset S) :
    part A (x ⊔ y) ω + part A (x ⊓ y) ω = part A x ω + part A y ω := by
  unfold part
  rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.cast_add, ← Nat.cast_add]
  apply congrArg (Nat.cast : ℕ → ℝ)
  change hits A (x i ∪ y i) (ω i) + hits A (x i ∩ y i) (ω i) = _
  unfold hits
  rw [Finset.filter_union, Finset.filter_inter_distrib, Finset.card_union_add_card_inter]

/-- The public value, defined on all subsets. -/
theorem public_submodular (J0 : (I → ℝ) → ℝ) (hJ : DR J0) (hm : 0 < m) :
    IsSubmodular (fun q : I → Fin m → Finset S => J0 (fun j => visible (q j))) := by
  apply pullback J0 hJ (fun q : I → Fin m → Finset S => fun j => visible (q j))
  · exact fun a b h i => sub_nonneg.mpr (h i)
  · exact fun q => ⟨fun j => (visible_bounds (q j) hm).1,
      fun j => (visible_bounds (q j) hm).2⟩
  · exact fun _ _ h j => visible_mono (h j)
  · exact fun x y => funext (fun j => visible_modular (x j) (y j))

/-- The hidden value is submodular for every shift, with the same shift
allowed to be reused across all public blocks. -/
theorem hidden_submodular (H : I → Finset S) (J : (I → ℝ) → (I → ℝ) → ℝ)
    (hJ : DR (Function.uncurry J)) (hm : 0 < m)
    (hH : ∀ j, (H j).Nonempty) (hC : ∀ j, ((H j)ᶜ).Nonempty) (ω : Fin m → S) :
    IsSubmodular (fun q : I → Fin m → Finset S =>
      J (fun j => part (H j) (q j) ω) (fun j => part (H j)ᶜ (q j) ω)) := by
  apply pullback (Function.uncurry J) hJ (fun q : I → Fin m → Finset S =>
    ((fun j => part (H j) (q j) ω), (fun j => part (H j)ᶜ (q j) ω)))
  · exact fun a b h => ⟨fun i => sub_nonneg.mpr (h.1 i), fun i => sub_nonneg.mpr (h.2 i)⟩
  · intro q
    exact ⟨⟨fun j => (part_bounds _ (q j) ω hm (hH j)).1,
      fun j => (part_bounds _ (q j) ω hm (hC j)).1⟩,
      ⟨fun j => (part_bounds _ (q j) ω hm (hH j)).2,
      fun j => (part_bounds _ (q j) ω hm (hC j)).2⟩⟩
  · intro x y h
    exact ⟨fun j => part_mono (H j) ω (h j), fun j => part_mono (H j)ᶜ ω (h j)⟩
  · intro x y
    exact Prod.ext (funext (fun j => part_modular (H j) ω (x j) (y j)))
      (funext (fun j => part_modular (H j)ᶜ ω (x j) (y j)))

end Tight.Submodular
