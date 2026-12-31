import StageSparse

/-! The weighted sparse rows with the correct sign, including the unknown
    set O only in the postcondition. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Tight.LocalMoves Tight.Greedy Tight.Exec Tight.MatroidRun
variable {n : ℕ} {A : Type} [Fintype A] (s : Stage) (u : Point (Fin n))
    (d : DenseList s u A) (f : Greedy.Sub n → ℝ) (a : State (Fin n) (s.Color n))

def diffDet (O : Greedy.Sub n) (X : s.g.Diag) :=
  (s.q:ℝ) * ∑ j, (d.prob X j:ℝ) * ∑ L, (s.openMass X L:ℝ) *
    (let Z := LocalBound.sample (d.set X j) a.W a.c L
     f (Z ∪ (O ∩ s.sparseSet u)) - f Z)

lemma diff_singletons (hf : Compare.Submodular f) (O : Greedy.Sub n) (X : s.g.Diag) :
    s.diffDet u d f a O X ≤ (s.q:ℝ) * ∑ i ∈ O ∩ s.sparseSet u, s.mDet u d f a X i := by
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast s.q_range.1.le)
  unfold mDet
  rw [sum_comm (s := O ∩ s.sparseSet u)]
  apply sum_le_sum
  intro j _
  rw [← mul_sum,sum_comm (s := O ∩ s.sparseSet u)]
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast d.nn X j)
  apply sum_le_sum
  intro L _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (Compare.singleton_gains hf _ _) ((s.mass_prob X).1 L)

lemma price_indicator (O : Greedy.Sub n) :
    (∑ i, s.dsDet u d f a i * vertex O i) =
      ∑ X, s.g.weights.sparse X * ((s.q:ℝ) * ∑ i ∈ O ∩ s.sparseSet u, s.mDet u d f a X i) := by
  have ht : (∑ i, s.dsDet u d f a i * vertex O i) =
      ∑ i ∈ O ∩ s.sparseSet u, ((s.q:ℝ) * ∑ X, s.g.weights.sparse X * s.mDet u d f a X i) := by
    simp only [vertex,dsDet,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [ht]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun X _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- Equation (6.12), simultaneously for every comparison set. -/
def SignedSparse (V : ℝ) : Prop :=
  ∀ O : Greedy.Sub n,
    -(∑ X, s.g.weights.sparse X * (s.sbDet u d f a X - s.diffDet u d f a O X)) ≤
      (∑ i, s.dsDet u d f a i * (vertex O i - u.real i)) + (s.η:ℝ)*V/4

theorem signed_of_good {M : Mat n} {V : ℝ} (hf : Compare.Submodular f)
    (h : s.SparseGood u d M f V a) : s.SignedSparse u d f a V := by
  intro O
  have hm := sum_le_sum (s := univ) (fun X _ => mul_le_mul_of_nonneg_left
    (s.diff_singletons u d f a hf O X) (s.g.weights.sparse_nn X))
  rw [← s.price_indicator] at hm
  simp only [mul_sub,sum_sub_distrib]
  linarith only [hm,h.2]

theorem selectSparse_signed [Encodable A] {E : Env (Fin n) ℝ} {O : Greedy.Sub n}
    {M : Mat n} {le : ℝ → ℝ → Bool}
    (ht : ∀ Y, E.test Y = true ↔ M.ind Y) (hx : Hull M u.real)
    (hc : ∀ a b, le a b = true ↔ a ≤ b) (hn : 0 < n)
    (hf : Compare.Submodular E.value) (hnn : ∀ U, 0 ≤ E.value U)
    (hb : 0 < baseValue E.value) (loops : ∀ i, M.ind {i})
    (ho : ∀ U, M.ind U → E.value U ≤ E.value O) (w : Rate) :
    (s.selectSparse u d le (baseValue E.value)).Pure ∧
    (s.selectSparse u d le (baseValue E.value)).Safe E w
      (s.searchCost w n (Fintype.card (s.Color n)) (Fintype.card (s.Outcomes n A)))
      (fun a => s.SparseGood u d M E.value (E.value O) a ∧
        s.SignedSparse u d E.value a (E.value O)) := by
  refine ⟨s.selectSparse_pure u d le _,?_⟩
  apply (s.selectSparse_spec u d ht hx hc hn hf hnn hb loops ho w).mono (le_refl _)
  exact fun a ha => ⟨ha,s.signed_of_good u d _ a hf ha⟩
end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.selectSparse_signed
