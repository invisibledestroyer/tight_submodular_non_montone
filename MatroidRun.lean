import Greedy
import Driver
import Cost
import Prefix

/-! Deterministic reduction on an actual matroid after deletion of loops.
    Only the local comparison oracle is supplied. The external algorithm
    does not receive the optimum or its indicator. -/
noncomputable section
namespace Tight.MatroidRun
open Finset
variable {n p : ℕ} (M : Greedy.Mat n) (f : Finset (Fin n) → ℝ)

def small (n : ℕ) : Finset (Finset (Fin n)) := insert ∅ (univ.image fun i => {i})

def baseValue : ℝ := (small n).sup' ⟨∅,mem_insert_self _ _⟩ f

lemma base_le {O : Finset (Fin n)} (loops : ∀ i, M.ind {i})
    (opt : ∀ A, M.ind A → f A ≤ f O) : baseValue f ≤ f O := by
  apply sup'_le
  intro A h
  apply opt
  rcases mem_insert.mp h with rfl|h
  · exact M.empty
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact loops i

lemma base_empty : f ∅ ≤ baseValue f := le_sup' f (mem_insert_self _ _)
lemma base_singleton (i : Fin n) : f {i} ≤ baseValue f :=
  le_sup' f (mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ i,rfl⟩))

theorem full_domain (hn : 0 < n) (hf : Compare.Submodular f) (h0 : 0 ≤ f ∅)
    (A : Finset (Fin n)) : f A ≤ n * baseValue f := by
  have hb := h0.trans (base_empty f)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rcases A.eq_empty_or_nonempty with rfl | ha
  · exact (base_empty f).trans (le_mul_of_one_le_left hb hn')
  have hh := Compare.singleton_gains hf ∅ A
  rw [empty_union] at hh
  have h1 : ∑ i ∈ A, (f (insert i ∅) - f ∅) ≤ ∑ _i ∈ A, (baseValue f - f ∅) :=
    sum_le_sum fun i _ => sub_le_sub (base_singleton f i) le_rfl
  rw [sum_const,nsmul_eq_mul] at h1
  have h2 : (A.card:ℝ) ≤ n := by exact_mod_cast (card_le_univ A).trans_eq (Fintype.card_fin n)
  have h3 : (1:ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr ha
  linarith only [hh,h1,mul_le_mul_of_nonneg_right h2 hb,mul_le_mul_of_nonneg_right h3 h0]

def solve (Λ η : ℝ) (query : Driver.Oracle n) : Finset (Fin n) :=
  if n = 0 ∨ baseValue f ≤ 0 then ∅
  else Driver.output (Greedy.region M) f query (Cost.scale n Λ η)

/-- A guarantee for any given nonnegative submodular function and matroid.
    The one local hypothesis concerns rows, feasibility and direction norms. -/
theorem guarantee {Λ η α : ℝ} {O : Finset (Fin n)} (query : Driver.Oracle n)
    (hf : Compare.Submodular f) (h0 : 0 ≤ f ∅) (loops : ∀ i, M.ind {i})
    (ho : M.ind O) (opt : ∀ A, M.ind A → f A ≤ f O)
    (hΛ : 0 < Λ) (hη : 0 < η) (hα : α ≤ 1)
    (inner : 0 < n → 0 < baseValue f →
      Driver.Valid (Greedy.region M) f M.ind query p η α (f O) (Λ*n*baseValue f)
        (Greedy.vertex O)) :
    M.ind (solve M f Λ η query) ∧ (α - 7*η)*f O ≤ f (solve M f Λ η query) := by
  unfold solve
  split
  · rename_i h
    refine ⟨M.empty,?_⟩
    rcases h with hn|hb
    · have he : O = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero
        ((card_le_univ O).trans_eq ((Fintype.card_fin n).trans hn)))
      rw [he]
      exact mul_le_of_le_one_left h0 (by linarith)
    · by_cases hn : n = 0
      · have he : O = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero
          ((card_le_univ O).trans_eq ((Fintype.card_fin n).trans hn)))
        rw [he]
        exact mul_le_of_le_one_left h0 (by linarith)
      have hu := full_domain f (Nat.pos_of_ne_zero hn) hf h0 O
      have hv : f O = 0 := le_antisymm (hu.trans (mul_nonpos_of_nonneg_of_nonpos
        (Nat.cast_nonneg _) hb)) (h0.trans (opt ∅ M.empty))
      rw [hv,mul_zero]
      exact h0
  · rename_i h
    replace h := not_or.mp h
    have hb0 := lt_of_not_ge h.2
    have hn := Nat.pos_of_ne_zero h.1
    have hs : 4 * Λ * n^2 ≤ (Cost.scale n Λ η:ℝ) * η := (div_le_iff₀ hη).mp (Nat.le_ceil _)
    have hs0 : 0 < Cost.scale n Λ η := by
      apply Nat.ceil_pos.mpr
      positivity
    exact Driver.paper_guarantee (inner hn hb0) hs0 (Greedy.Hull.point ho)
      hΛ.le hb0.le (base_le M f loops opt) hs

end Tight.MatroidRun
