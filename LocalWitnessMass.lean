import StageLaw

/-! Joint marginals of the witness distribution before averaging over the
retained comparison set. No independence of dense coordinates is needed. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Tight.Compare Tight.LocalMoves
variable {n : ℕ} {A : Type} [Fintype A] (s : Stage) (u : Point (Fin n))
    (T : Finset (Fin n)) (a : State (Fin n) (s.Color n))
    (D : A → Finset (Fin n)) (μ : A → ℝ)

def witnessMass (o : A × Finset (s.Color n)) :=
  μ o.1 * (s.openMass s.g.origin o.2:ℝ)

def witnessSet (o : A × Finset (s.Color n)) :=
  LocalBound.sample (D o.1) a.W a.c o.2 ∪ (T ∩ s.sparseSet u)

lemma witness_nn (hμ : ∀ j, 0 ≤ μ j) (o : A × Finset (s.Color n)) :
    0 ≤ s.witnessMass μ o :=
  mul_nonneg (hμ _) ((s.mass_prob _).1 _)

lemma witness_total (hsum : ∑ j, μ j = 1) :
    ∑ o : A × Finset (s.Color n), s.witnessMass μ o = 1 := by
  simp only [witnessMass,Fintype.sum_prod_type,← mul_sum,
    (s.mass_prob (n := n) s.g.origin).2,mul_one,hsum]

lemma joint_left (i : Fin n) :
    marginal (s.witnessMass μ)
      (fun o : A × Finset (s.Color n) => D o.1) i = marginal μ D i := by
  simp only [marginal,Fintype.sum_prod_type,witnessMass]
  apply sum_congr rfl
  intro j _
  by_cases hj : i ∈ D j
  · simp only [if_pos hj,← mul_sum,(s.mass_prob (n := n) s.g.origin).2,mul_one]
  simp only [if_neg hj,sum_const_zero]

lemma joint_color (hsum : ∑ j, μ j = 1) (k : s.Color n) :
    marginal (s.witnessMass μ)
      (fun o : A × Finset (s.Color n) => o.2) k = (s.colorProb s.g.origin:ℝ) := by
  have h : marginal (fun O => (s.openMass s.g.origin O:ℝ)) id k =
      (s.colorProb s.g.origin:ℝ) := by
    simp_rw [s.mass_eq]
    exact Sampling.marginal_mean (s.fullColors n) (fun _ => s.colorProb s.g.origin) k
  rw [← h]
  simp only [marginal,witnessMass,Fintype.sum_prod_type,id_eq]
  have e (j : A) (O : Finset (s.Color n)) :
      (if k ∈ O then μ j * (s.openMass s.g.origin O:ℝ) else 0) =
      μ j * (if k ∈ O then (s.openMass s.g.origin O:ℝ) else 0) := by
    rw [mul_ite,mul_zero]
  simp only [e,← mul_sum,← sum_mul,hsum,one_mul]

lemma witness_in (hμ : ∀ j, 0 ≤ μ j) (hsum : ∑ j, μ j = 1)
    (hin : ∀ i ∈ T, s.dense (u.x i) → 1-(s.η:ℝ) ≤ marginal μ D i)
    (i : Fin n) (hi : i ∈ s.retained u T) :
    1-(s.η:ℝ) ≤ marginal (s.witnessMass μ) (s.witnessSet u T a D) i := by
  obtain ⟨ht,hn⟩ := mem_filter.mp hi
  rcases s.cases (u.x i) with hs|hs|hd
  · have h (o : A × Finset (s.Color n)) : i ∈ s.witnessSet u T a D o :=
      mem_union_right _ (mem_inter.mpr ⟨ht,mem_filter.mpr ⟨mem_univ _,hs⟩⟩)
    simp only [marginal,if_pos (h _),s.witness_total μ hsum]
    exact sub_le_self _ (by exact_mod_cast s.pos.le)
  · exact (hn hs).elim
  apply (hin i ht hd).trans
  rw [← s.joint_left (n := n) D μ i]
  apply sum_le_sum
  intro o _
  by_cases ho : i ∈ D o.1
  · have h : i ∈ s.witnessSet u T a D o := mem_union_left _ (mem_union_left _ ho)
    simp only [if_pos ho,if_pos h,le_refl]
  rw [if_neg ho]
  split
  · exact s.witness_nn μ hμ _
  exact le_rfl

lemma witness_out (hw : a.W ⊆ s.sparseSet u)
    (hμ : ∀ j, 0 ≤ μ j) (hsum : ∑ j, μ j = 1)
    (hd : ∀ j i, i ∈ D j → s.dense (u.x i))
    (hout : ∀ i, i ∉ T → s.dense (u.x i) → marginal μ D i ≤ s.η)
    (i : Fin n) (hi : i ∉ s.retained u T) :
    marginal (s.witnessMass μ) (s.witnessSet u T a D) i ≤ s.η := by
  have hs : i ∉ T ∩ s.sparseSet u := by
    intro h
    obtain ⟨ht,h'⟩ := mem_inter.mp h
    exact hi (mem_filter.mpr ⟨ht,fun he => he.1.not_ge (mem_filter.mp h').2⟩)
  by_cases he : s.dense (u.x i)
  · have ht : i ∉ T := fun h => hi (mem_filter.mpr ⟨h,fun hh => hh.2.not_ge he⟩)
    have hn : i ∉ a.W := fun h => s.exclusive (mem_filter.mp (hw h)).2 he
    apply le_trans _ (hout i ht he)
    rw [← s.joint_left (n := n) D μ i]
    simp [marginal,witnessSet,LocalBound.sample,hs,hn]
  have hsmall : (s.colorProb s.g.origin:ℝ) ≤ s.η :=
    (s.color_limits _).2.trans (by exact_mod_cast s.nu_le)
  apply le_trans _ hsmall
  rw [← s.joint_color μ hsum (a.c i)]
  apply sum_le_sum
  intro o _
  by_cases ho : i ∈ s.witnessSet u T a D o
  · have hc : a.c i ∈ o.2 :=
      (mem_filter.mp ((mem_union.mp ((mem_union.mp ho).resolve_right hs)).resolve_left
        (fun h => he (hd _ i h)))).2
    simp only [if_pos ho,if_pos hc,le_refl]
  rw [if_neg ho]
  split
  · exact s.witness_nn μ hμ _
  exact le_rfl

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.witness_in
#print axioms Tight.FiniteLP.Stage.witness_out
