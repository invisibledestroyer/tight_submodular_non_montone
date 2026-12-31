import GridCoeff

noncomputable section
namespace Tight.FiniteLP.Mesh
open Tight.Lift Tight.Saturation Set
open scoped ContDiff

lemma abs_product {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ c) : |a*b| ≤ c := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb

namespace Recipe
variable {g : Mesh} (S : Recipe g) {x : X g.d} {q : ℚ} {M : ℝ}

def residual (j : Fin g.d) := denseError S.η S.σ g.sol j ∘ g.chart S.B
def contribution (j : Fin g.d) := term j (S.residual j)

lemma dense_cd (j : Fin g.d) : ContDiff ℝ ∞ (denseError S.η S.σ g.sol j) :=
  (contDiff_const.mul ((part_smooth (S.table.smooth false) (some (j,true))).comp g.dup_cd)).sub
    (contDiff_const.mul ((part_smooth (S.table.smooth false) (some (j,false))).comp g.dup_cd))

lemma residual_cd (j : Fin g.d) : ContDiff ℝ ∞ (S.residual j) :=
  (S.dense_cd j).comp (g.chart_smooth S.B)

lemma contribution_cd (j : Fin g.d) : ContDiff ℝ ∞ (S.contribution j) :=
  term_cd (S.residual_cd j) j

lemma speed_abs (x : X g.d) (i : Lift.Axis g.d) : |g.chartSpeed S.B i x| ≤ 1 := by
  obtain ⟨hl,hu⟩ := g.chartSpeed_range S.B i x
  rwa [abs_of_nonneg hl]

lemma residual_bound (hM : ∀ b, |Q S.B b| ≤ M) (hx : box (g.addPair q) x) (k : Fin g.d) :
    |S.residual k x| ≤ S.ε ∧
    (∀ i, |dir (S.residual k) i x| ≤ S.ε) ∧
    ∀ i j, |entry (S.residual k) x i j| ≤ (1+M)*S.ε := by
  have h := S.table.dense _ (g.chart_region S.hB hx) k
  refine ⟨h [] (by simp),?_,?_⟩
  · intro i
    rw [residual,chart_dir (S.dense_cd k) S.hB]
    exact abs_product (S.speed_abs x i) (h [g.target i] (by simp))
  intro i j
  rw [residual,chart_entry (S.dense_cd k) S.hB]
  have hs : |g.secondFactor S.B i j x| ≤ M := by
    unfold secondFactor
    split
    · exact hM _
    rw [abs_zero]
    exact (abs_nonneg _).trans (hM 0)
  apply (abs_add_le _ _).trans
  rw [show (1+M)*S.ε = M*S.ε + S.ε by ring]
  apply add_le_add
  · rw [abs_mul]
    exact mul_le_mul hs (h [g.target j] (by simp)) (abs_nonneg _) ((abs_nonneg _).trans hs)
  exact abs_product (S.speed_abs x j) (abs_product (S.speed_abs x i)
    (h [g.target i,g.target j] (by simp)))

lemma contribution_bound (hM : ∀ b, |Q S.B b| ≤ M) (hx : box (g.addPair q) x) (k : Fin g.d) :
    |S.contribution k x| ≤ S.ε ∧
    ∀ i j, |entry (S.contribution k) x i j| ≤ (3+M)*S.ε := by
  obtain ⟨h₀,h₁,h₂⟩ := S.residual_bound hM hx k
  refine ⟨abs_product (linCoeff_box hx k) h₀,?_⟩
  intro i j
  rw [contribution,entry_term (S.residual_cd k)]
  apply (abs_add_le _ _).trans
  rw [show (3+M)*S.ε = S.ε + (S.ε + (1+M)*S.ε) by ring]
  exact add_le_add (abs_product (slopeCoeff_bound k j) (h₁ i))
    ((abs_add_le _ _).trans (add_le_add (abs_product (slopeCoeff_bound k i) (h₁ j))
      (abs_product (linCoeff_box hx k) (h₂ i j))))

lemma contribution_zero (ht : 4*S.B < g.proj x 0) (k : Fin g.d) (i j : Lift.Axis g.d)
    (he : i.1 = 0 ∨ j.1 = 0) : entry (S.contribution k) x i j = 0 := by
  have h : 2*S.B < g.proj x 0 := by linarith only [ht,S.hb]
  have hp := (after S.hB h.le).2
  have hq := (off S.hB (show g.proj x 0 ∉ Icc S.B (2*S.B) from fun h' => h.not_ge h'.2)).1
  rw [g.proj_zero] at hp hq
  have hz : g.secondFactor S.B i j x = 0 := by simp [secondFactor,hq]
  rw [contribution,entry_term (S.residual_cd k),residual,chart_dir (S.dense_cd k) S.hB,
    chart_dir (S.dense_cd k) S.hB,chart_entry (S.dense_cd k) S.hB,hz]
  rcases he with hi|hj
  · simp [slopeCoeff_zero k hi,chartSpeed,hi,hp]
  simp [slopeCoeff_zero k hj,chartSpeed,hj,hp]

lemma ref_entry (x : X g.d) (i j : Lift.Axis g.d) :
    entry S.refCorr x i j = ∑ k, entry (S.contribution k) x i j :=
  entry_sum S.contribution_cd x i j

lemma ref_zero (ht : 4*S.B < g.proj x 0) (i j : Lift.Axis g.d) (he : i.1 = 0 ∨ j.1 = 0) :
    entry S.refCorr x i j = 0 := by
  rw [S.ref_entry]
  exact Finset.sum_eq_zero fun k _ => S.contribution_zero ht k i j he

end Recipe
end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Recipe.contribution_bound
#print axioms Tight.FiniteLP.Mesh.Recipe.ref_zero
