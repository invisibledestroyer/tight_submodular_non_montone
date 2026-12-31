import LocalMovePack
import LocalMoveQuery

/-! Deterministic residual local search with explicit value and independence
queries. Its optimizer is computed from a frozen rational sample table. -/
namespace Tight.FiniteLP.Stage
open Finset Tight.LocalMoves Tight.Exec Tight.SearchBound Tight.Greedy

variable {n : ℕ} {C Ω R : Type} [DecidableEq C] [Fintype C] [Encodable C]
    [Fintype Ω] [Encodable Ω] (s : Stage)

def searchCost (w : Rate) (n h t : ℕ) :=
  s.moveLimit n h * (s.resCost w n + (t*w.value + t*w.value))

theorem major_searchCost (w : Rate) {h t : ℕ → ℕ} (hh : Major h) (ht : Major t) :
    Major (fun n => s.searchCost w n (h n) (t n)) :=
  (s.major_moves hh).mul ((s.major_resCost w).add
    ((ht.mul (Major.const w.value)).add (ht.mul (Major.const w.value))))

variable (u : Point (Fin n)) (p : Table (Fin n) C Ω)

def querySearch [Field R] (le : R → R → Bool) (B : R) (c₀ : C) :
    Prog (Fin n) R (State (Fin n) C) :=
  queryWalk (s.queryRes u) (fun a => p.evaluate a) le (s.moveThreshold n B)
    (s.scanLimit n) (start c₀)

theorem querySearch_pure [Field R] (le : R → R → Bool) (B : R) (c₀ : C) :
    (s.querySearch u p le B c₀).Pure :=
  queryWalk_pure _ _ (s.queryRes_pure u) (fun a => p.evaluate_pure a) _ _

theorem querySearch_exact (E : Env (Fin n) ℝ) (le : ℝ → ℝ → Bool)
    (B : ℝ) (c₀ : C) (w : Rate) :
    (s.querySearch u p le B c₀).Safe E w
      (s.searchCost w n (Fintype.card C) (Fintype.card Ω))
      (· = s.search u E.test (p.law.Φ E.value) le B c₀) := by
  have he := queryWalk_safe le (s.moveThreshold n B)
    (fun A => s.queryRes_safe u A E w) (fun a => p.evaluate_safe a E w)
    (s.scanLimit n) (start c₀)
  rw [Fintype.card_fin,← Nat.mul_assoc,s.move_count] at he
  exact he

variable {M : Mat n} {E : Env (Fin n) ℝ} {le : ℝ → ℝ → Bool} {B : ℝ}
    (ht : ∀ Y, E.test Y = true ↔ M.ind Y) (hx : Hull M u.real)
    (hc : ∀ a b, le a b = true ↔ a ≤ b)
    (hn : 0 < n) (hb : 0 < B) (hf : ∀ U, 0 ≤ E.value U ∧ E.value U ≤ n*B)
    (hm : ∀ o, 0 ≤ p.μ o) (hr : ∑ o, p.μ o ≤ s.g.Rpass s.η)

omit [Encodable C] [Fintype C] [Encodable Ω] in
include hb hf hm hr in
lemma potential_bounds (a : State (Fin n) C) :
    0 ≤ p.law.Φ E.value a ∧ p.law.Φ E.value a ≤ (s.g.Rpass s.η:ℝ)*n*B := by
  unfold Law.Φ avg
  have hp (o : Ω) : 0 ≤ p.law.μ o := by
    change 0 ≤ (p.μ o:ℝ)
    exact_mod_cast hm o
  have hr' : ∑ o, p.law.μ o ≤ (s.g.Rpass s.η:ℝ) := by
    change ∑ o, (p.μ o:ℝ) ≤ _
    exact_mod_cast hr
  refine ⟨sum_nonneg fun o _ => mul_nonneg (hp o) (hf _).1,?_⟩
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right hr'
    (mul_nonneg (Nat.cast_nonneg _) hb.le))
  rw [sum_mul]
  exact sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hf _).2 (hp o)

include ht hx hc hn hb hf hm hr in
theorem querySearch_safe (c₀ : C) (w : Rate) :
    (s.querySearch u p le B c₀).Safe E w
      (s.searchCost w n (Fintype.card C) (Fintype.card Ω))
      (Stable (s.res u M.ind) (p.law.Φ E.value) (s.moveThreshold n B)) := by
  have hv := s.potential_bounds p hb hf hm hr
  apply (s.querySearch_exact u p E le B c₀ w).mono (le_refl _)
  rintro _ rfl
  exact s.search_spec u ht hx hc hn hb c₀ (hv _).1 (fun a _ => (hv a).2)

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.querySearch_pure
#print axioms Tight.FiniteLP.Stage.querySearch_safe
#print axioms Tight.FiniteLP.Stage.major_searchCost
