import DenseArmBound
import DenseArmQuery

/-! Queries for all dense prices. The input sampler is called at a prefix
and a support index, so the program does not enumerate all subsets. -/
namespace Tight.FiniteLP.Stage
open Finset Tight.Exec Tight.LocalMoves Tight.DenseArm Tight.LocalBound
variable {n : ℕ} {A R : Type} [Fintype A] [Encodable A] (s : Stage)
    (u : Point (Fin n)) (c : Coupled s u A) (a : State (Fin n) (s.Color n))

def nodeTable (w : A → ℚ) (D : A → Finset (Fin n)) (X : s.g.Diag) :
    Table (Fin n) (s.Color n) (A × Finset (s.Color n)) where
  μ o := w o.1 * s.openMass X o.2
  r _ := s.colorProb X
  dense o := (D o.1).filter (fun i => s.dense (u.x i))
  colors o := o.2

/-- The oracle routine itself uses only rational weights, set operations,
and addition, subtraction and rational scalar multiplication on the responses. -/
def nodePricesRead [Field R] (w : A → ℚ)
    (D : s.g.Dense → Finset (Fin n) → A → Finset (Fin n)) :
    Prog (Fin n) R (s.g.Dense → Fin n → R) :=
  batch (fun j : s.g.Dense => chain (fun U => (s.nodeTable u w (D j U) j.1).evaluate a)
    s.γ (s.nodeOrder u j.2)) (Encodable.sortedUniv s.g.Dense)

noncomputable def nodeInput (j : s.g.Dense) (U : Finset (Fin n)) : A → Finset (Fin n) :=
  c.Y (bump (s.nodeRate u ∅ j.1.val) (U ∩ s.armSet u j.2) ((s.q:ℝ)*s.γ))

noncomputable def nodePricesProg [Field R] : Prog (Fin n) R (s.g.Dense → Fin n → R) :=
  s.nodePricesRead u a c.w (s.nodeInput u c)

def nodePricesCost (n t : ℕ) (w : Rate) :=
  Fintype.card s.g.Dense * ((n+1) * (t * Fintype.card (Finset (s.Color n)) * w.value))

theorem major_nodePricesCost (w : Rate) {t : ℕ → ℕ} (ht : Major t) :
    Major (fun n => s.nodePricesCost n (t n) w) :=
  (Major.const _).mul ((Major.size.add (Major.const 1)).mul
    ((ht.mul s.major_searchColors.2).mul (Major.const _)))

theorem nodePrices_pure [Field R] : (s.nodePricesProg u c a : Prog (Fin n) R _).Pure := by
  apply batch_pure
  intro j
  apply chain_pure
  exact fun _ => Table.evaluate_pure _ _

lemma nodeInput_safe (E : Env (Fin n) ℝ) (w : Rate) (j : s.g.Dense) (U : Finset (Fin n)) :
    ((s.nodeTable u c.w (s.nodeInput u c j U) j.1).evaluate a).Safe E w
      (Fintype.card A * Fintype.card (Finset (s.Color n)) * w.value)
      (· = s.armChain u a (s.colorProb j.1) E.value (fun o => (c.w o:ℝ)) c.Y
        (s.nodeRate u ∅ j.1.val) (s.armSet u j.2) U) := by
  apply (Table.evaluate_exact _ _ E w).mono (by rw [Fintype.card_prod])
  rintro _ rfl
  rw [armChain,armEval,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro o _
  rw [armTest,← Sampling.product_law (s.fullColors n).1]
  simp only [Table.query,nodeTable,nodeInput,Rat.smul_def,s.mass_eq,Rat.cast_mul,
    payoff,LocalBound.sample,mul_sum,mul_assoc,id_eq]

/-- One initial evaluation and one more per element in the class. -/
lemma nodeChain_safe (E : Env (Fin n) ℝ) (w : Rate) (j : s.g.Dense) :
    (chain (fun U => (s.nodeTable u c.w (s.nodeInput u c j U) j.1).evaluate a)
      s.γ (s.nodeOrder u j.2)).Safe E w
      (((s.armSet u j.2).card + 1) *
        (Fintype.card A * Fintype.card (Finset (s.Color n)) * w.value))
      (· = s.nodePrice u a E.value (fun o => (c.w o:ℝ)) c.Y j) := by
  have h := List.toFinset_card_of_nodup (s.nodeOrder_nodup u j.2)
  rw [s.nodeOrder_full] at h
  rw [h]
  exact chain_safe _ (s.nodeInput_safe u c a E w j) _

theorem nodePrices_safe (E : Env (Fin n) ℝ) (w : Rate) :
    (s.nodePricesProg u c a).Safe E w (s.nodePricesCost n (Fintype.card A) w)
      (· = s.nodePrice u a E.value (fun o => (c.w o:ℝ)) c.Y) := by
  have h : Fintype.card s.g.Dense = (Encodable.sortedUniv s.g.Dense).length := by
    simpa using List.toFinset_card_of_nodup (Encodable.sortedUniv_nodup s.g.Dense)
  rw [nodePricesCost,h]
  unfold nodePricesProg nodePricesRead
  apply batch_safe _ _ _ (fun j => Encodable.mem_sortedUniv j)
  intro j
  refine (s.nodeChain_safe u c a E w j).mono ?_ (fun _ => id)
  apply Nat.mul_le_mul_right
  exact Nat.add_le_add_right (by simpa using card_le_univ (s.armSet u j.2)) _

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.nodePrices_pure
#print axioms Tight.FiniteLP.Stage.nodeChain_safe
#print axioms Tight.FiniteLP.Stage.nodePrices_safe
#print axioms Tight.FiniteLP.Stage.major_nodePricesCost
