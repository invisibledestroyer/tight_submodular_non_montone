import LocalWitnessMass

namespace Tight.FiniteLP.Stage
open Finset Tight.Compare Tight.LocalMoves Tight.LocalBound
variable {n : ℕ} {A : Type} [Fintype A] (s : Stage) (u : Point (Fin n))
    (T : Finset (Fin n)) (a : State (Fin n) (s.Color n))
    (D : A → Finset (Fin n)) (μ : A → ℝ) {f : Finset (Fin n) → ℝ}

/-- Witness at the corner, for one fixed thinning of the comparison set. -/
theorem fixed_witness (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hw : a.W ⊆ s.sparseSet u) (hμ : ∀ j, 0 ≤ μ j) (hsum : ∑ j, μ j = 1)
    (hd : ∀ j i, i ∈ D j → s.dense (u.x i))
    (hin : ∀ i ∈ T, s.dense (u.x i) → 1-(s.η:ℝ) ≤ marginal μ D i)
    (hout : ∀ i, i ∉ T → s.dense (u.x i) → marginal μ D i ≤ s.η) :
    (1-3*(s.η:ℝ)) * f (s.retained u T) ≤
      (1-(s.q:ℝ)) * (∑ j, μ j * ∑ O, (s.openMass s.g.origin O:ℝ) *
        f (sample (D j) a.W a.c O)) +
      (s.q:ℝ) * (∑ j, μ j * ∑ O, (s.openMass s.g.origin O:ℝ) *
        f (sample (D j) a.W a.c O ∪ (T ∩ s.sparseSet u))) := by
  have he : (0:ℝ) ≤ s.η := by exact_mod_cast s.pos.le
  have hq : (0:ℝ) ≤ s.q ∧ (s.q:ℝ) ≤ 1 :=
    ⟨by exact_mod_cast s.q_range.1.le,by exact_mod_cast s.q_range.2.le⟩
  have h := witness_marginals hf hn (s.witness_nn μ hμ) (s.witness_total μ hsum)
    (s.retained u T) (s.witnessSet u T a D) he he
    (s.witness_in u T a D μ hμ hsum hin) (s.witness_out u T a D μ hw hμ hsum hd hout)
  simp only [Fintype.sum_prod_type,witnessMass,witnessSet,mul_assoc,← mul_sum] at h
  have hb : 1-3*(s.η:ℝ) ≤ (s.q:ℝ)*(1-(s.η:ℝ)-s.η) := by
    rw [q,Rat.cast_sub,Rat.cast_one]
    linarith only [sq_nonneg (s.η:ℝ)]
  refine (mul_le_mul_of_nonneg_right hb (hn _)).trans ?_
  rw [mul_assoc]
  apply le_add_of_nonneg_of_le
  · exact mul_nonneg (sub_nonneg.mpr hq.2)
      (sum_nonneg fun j _ => mul_nonneg (hμ j) (sum_nonneg fun O _ =>
        mul_nonneg ((s.mass_prob _).1 O) (hn _)))
  exact mul_le_mul_of_nonneg_left h hq.1

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.fixed_witness
