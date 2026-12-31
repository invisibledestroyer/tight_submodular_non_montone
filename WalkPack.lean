import WalkBase

/-! A global feasibility test on the entire grid. Only the packing
routine queries the oracle. All capacity checks on the slack coordinate
are equivalent to one comparison of the total mass. -/
namespace Tight.GridRound
open Finset Tight.Exec Tight.DetRound
variable {I R : Type} [DecidableEq I] [Fintype I]

def RealCaps (q : ℕ) (test : Finset I → Bool) (z : Option I → ℕ) : Prop :=
  ∀ A : Finset I, (∑ i ∈ A, z (some i)) ≤ q * Packing.rank test A

lemma feasible_iff {q : ℕ} {test : Finset I → Bool} {z : Option I → ℕ} :
    Feasible (capacity q test) z ↔
      (∑ i, z i) ≤ q * Fintype.card I ∧ RealCaps q test z := by
  constructor
  · intro h
    refine ⟨by simpa [capacity] using h univ,?_⟩
    intro A
    have he : originals (A.image some) = A := by ext; simp [originals]
    have hc := h (A.image some)
    rw [capacity,if_neg (by simp),he,sum_image (by
      intro i _ j _ h
      exact Option.some.inj h)] at hc
    exact hc
  rintro ⟨ht,hr⟩ A
  rw [capacity]
  split
  · exact (sum_le_sum_of_subset (subset_univ _)).trans ht
  rename_i ha
  have he : (originals A).image some = A := by
    ext i
    cases i <;> simp [originals,ha]
  refine le_trans (b := ∑ i ∈ originals A, z (some i)) ?_ (hr _)
  conv_lhs => rw [← he,sum_image (by intro i _ j _ h; exact Option.some.inj h)]

omit [Fintype I] in
lemma realCaps_le {q : ℕ} {test : Finset I → Bool} {z : Option I → ℕ}
    (h : RealCaps q test z) (i : I) : z (some i) ≤ q := by
  have hr : Packing.rank test {i} ≤ 1 :=
    Packing.rank_le (P := fun Y => test Y = true) (fun _ => Iff.rfl)
      (fun _ _ hs => (card_le_card hs).trans (card_singleton _).le)
  simpa using (h {i}).trans (Nat.mul_le_mul_left q hr)

lemma feasible_le {q : ℕ} {test : Finset I → Bool} {z : Option I → ℕ}
    (h : Feasible (capacity q test) z) (i : I) : z (some i) ≤ q :=
  realCaps_le (feasible_iff.mp h).2 i

def gridLabels (q : ℕ) (z : Option I → ℕ) : Finset (I × Fin q) :=
  univ.filter fun e => e.2.val < z (some e.1)

lemma grid_card (q : ℕ) (z : Option I → ℕ) (hz : ∀ i, z (some i) ≤ q) (A : Finset I) :
    ((gridLabels q z).filter fun e => e.1 ∈ A).card = ∑ i ∈ A, z (some i) := by
  rw [gridLabels,filter_filter,card_filter,Fintype.sum_prod_type]
  conv_rhs => rw [← univ_inter A,← filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ A
  · simp only [hi,and_true,if_true,← card_filter,Fin.card_filter_val_lt,min_eq_right (hz i)]
  simp [hi]

def gridCost (q n : ℕ) (w : Rate) := packCost (n*q) q w

theorem major_gridCost (q : ℕ) (w : Rate) : Major (fun n => gridCost q n w) := by
  have h := Major.size.mul (Major.const q)
  exact h.mul ((h.mul ((Major.const q).mul (h.add (Major.const 1)))).mul (Major.const w.test))

variable [Encodable I]

def gridEdges (I : Type) [Fintype I] [Encodable I] (q : ℕ) :=
  Encodable.sortedUniv ((I × Fin q) × Fin q)

def gridCheck (q : ℕ) (z : Option I → ℕ) : Prog I R Bool :=
  if ∀ i, z (some i) ≤ q then
    (packProg Prod.fst (gridEdges I q) (gridLabels q z)).bind fun r =>
      .done (decide (r.1 = gridLabels q z))
  else .done false

def checkCap (q : ℕ) (z : Option I → ℕ) : Prog I R Bool :=
  if (∑ i, z i) ≤ q * Fintype.card I then gridCheck q z else .done false

theorem gridCheck_pure (q : ℕ) (z : Option I → ℕ) : (gridCheck q z (R := R)).Pure := by
  rw [gridCheck]
  split
  · exact (pack_pure _ _ _).bind fun _ => True.intro
  exact True.intro

theorem checkCap_pure (q : ℕ) (z : Option I → ℕ) : (checkCap q z (R := R)).Pure := by
  rw [checkCap]
  split
  · exact gridCheck_pure _ _
  exact True.intro

variable {P : Finset I → Prop} {E : Env I R}
    (M : Packing.Independent P) (ht : ∀ U, E.test U = true ↔ P U)
include M ht

theorem gridCheck_safe (q : ℕ) (z : Option I → ℕ) (w : Rate) :
    (gridCheck q z).Safe E w (gridCost q (Fintype.card I) w)
      (fun b => b = true ↔ RealCaps q E.test z) := by
  rw [gridCheck]
  split
  · rename_i hz
    have he (e) : e ∈ gridEdges I q := Encodable.mem_sortedUniv _
    have hp := pack_safe Prod.fst (gridEdges I q) (gridLabels q z) E w
    rw [Fintype.card_prod,Fintype.card_fin] at hp
    apply hp.bind (c := 0)
    rintro _ rfl
    rw [Prog.Safe]
    apply (Packing.canTest_spec (Packing.single_matroid Prod.fst M)
      (Packing.singleTest_spec Prod.fst ht) he (gridLabels q z)).trans
    rw [Packing.capacity Prod.fst M ht he]
    simp only [RealCaps,grid_card q z hz,Fintype.card_fin]
  rename_i hz
  rw [Prog.Safe]
  exact ⟨by intro h; contradiction,fun h => False.elim (hz (realCaps_le h))⟩

theorem checkCap_safe (q : ℕ) (z : Option I → ℕ) (w : Rate) :
    (checkCap q z).Safe E w (gridCost q (Fintype.card I) w)
      (fun b => b = true ↔ Feasible (capacity q E.test) z) := by
  rw [checkCap]
  split
  · rename_i hz
    exact (gridCheck_safe M ht q z w).mono le_rfl
      (fun b hb => hb.trans (by rw [feasible_iff,and_iff_right hz]))
  rename_i hz
  rw [Prog.Safe]
  exact ⟨by intro h; contradiction,fun h => False.elim (hz (feasible_iff.mp h).1)⟩

end Tight.GridRound
#print axioms Tight.GridRound.checkCap_pure
#print axioms Tight.GridRound.checkCap_safe
#print axioms Tight.GridRound.major_gridCost
