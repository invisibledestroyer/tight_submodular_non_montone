import DenseArmError

/-! Recovering the dense price after averaging over the unknown thinning. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Tight.Compare Tight.DenseArm Tight.Sampling Finset

variable {I Ω : Type} [DecidableEq I] [Fintype I] [Fintype Ω] (s : Stage)
    (u : Point I) (O : Finset I) (j : Fin s.g.d) (g : I → ℝ)

lemma scaled_support {l : List I} (h : l.toFinset = s.armSet u j) (k : Finset I → ℝ)
    (i : I) (hi : i ∉ s.armSet u j) : scaled k (s.γ:ℝ) l i = 0 := by
  have hn : i ∉ l := by simpa [← h] using hi
  rw [scaled,price_zero _ _ hn,zero_div]

lemma arm_marginal {l : List I} (hl : Full l)
    (i : I) (hi : i ∈ s.armSet u j) :
    marginal (mass l (fun t => s.label (u.x t) (decide (t ∈ O)))) id i =
        vertex O i * ((s.g.p j:ℝ)/u.real i) := by
  rw [marginal_mean hl]
  obtain ⟨hd,hj⟩ := (s.arm_mem u j i).mp hi
  by_cases ho : i ∈ O <;> simp [label,keep,hj,hd,ho,vertex,Point.real]

variable (μ : Ω → ℝ) (T : Ω → Finset I)
    (hs : ∀ i, i ∉ s.armSet u j → g i = 0)

include hs

omit [DecidableEq I] in
lemma arm_total : (∑ i ∈ s.armSet u j, g i) = ∑ i, g i :=
  sum_subset (subset_univ _) fun i _ hi => hs i hi

theorem arm_plus
    (hm : ∀ i ∈ s.armSet u j, marginal μ T i = vertex O i * ((s.g.p j:ℝ)/u.real i)) :
    (∑ o, μ o * ∑ i ∈ s.armSet u j ∩ T o, g i) =
        ∑ i, vertex O i * ((s.g.p j:ℝ)/u.real i) * g i := by
  have he (o : Ω) :
      (∑ i ∈ s.armSet u j ∩ T o, g i) = ∑ i ∈ s.armSet u j, if i ∈ T o then g i else 0 :=
    by rw [← sum_filter,filter_mem_eq_inter]
  simp only [he,mul_sum]
  rw [sum_comm]
  refine Eq.trans ?_ (sum_subset (s₁ := s.armSet u j) (s₂ := univ)
    (f := fun i => vertex O i * ((s.g.p j:ℝ)/u.real i) * g i)
    (subset_univ _) (fun i _ h => by simp only [hs i h,mul_zero]))
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw [← hm _ hi,marginal,sum_mul]
  apply sum_congr rfl
  intro o _
  split <;> simp

theorem arm_minus (ht : ∑ o, μ o = 1) :
    (∑ o, μ o * ∑ i ∈ s.armSet u j \ T o, g i) =
      (∑ i, g i) - (∑ o, μ o * ∑ i ∈ s.armSet u j ∩ T o, g i) := by
  rw [eq_sub_iff_add_eq,← sum_add_distrib]
  have h (o : Ω) :
      (∑ i ∈ s.armSet u j \ T o, g i) + (∑ i ∈ s.armSet u j ∩ T o, g i) = ∑ i, g i := by
    have he : s.armSet u j \ T o = s.armSet u j \ (s.armSet u j ∩ T o) := by
      ext i
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [he,← s.arm_total u j g hs]
    exact sum_sdiff inter_subset_left
  simp only [← mul_add,h,← sum_mul,ht,one_mul]

/-- (6.6) for a common support and every admissible thinning distribution. -/
theorem arm_balance (ht : ∑ o, μ o = 1)
    (hm : ∀ i ∈ s.armSet u j, marginal μ T i = vertex O i * ((s.g.p j:ℝ)/u.real i)) :
    (1-(s.g.p j:ℝ)) * (∑ o, μ o * ∑ i ∈ s.armSet u j ∩ T o, g i) -
      (s.g.p j:ℝ) * (∑ o, μ o * ∑ i ∈ s.armSet u j \ T o, g i) =
      ∑ i, ((s.g.p j:ℝ)/u.real i) * g i * (vertex O i - u.real i) := by
  rw [s.arm_minus u j g μ T hs ht,s.arm_plus u O j g μ T hs hm]
  simp only [mul_sum,mul_sub,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s.armSet u j
  · have h := s.arm_pos u j hi
    field_simp
    ring
  rw [hs i hi]
  ring

theorem arm_balance_product {l : List I} (hl : Full l) :
    let ν := mass l (fun i => (s.label (u.x i) (decide (i ∈ O)):ℝ))
    (1-(s.g.p j:ℝ)) * (∑ T, ν T * ∑ i ∈ s.armSet u j ∩ T, g i) -
      (s.g.p j:ℝ) * (∑ T, ν T * ∑ i ∈ s.armSet u j \ T, g i) =
      ∑ i, ((s.g.p j:ℝ)/u.real i) * g i * (vertex O i - u.real i) := by
  have hp : ProbVec (fun i => (s.label (u.x i) (decide (i ∈ O)):ℝ)) :=
    fun i => by dsimp only; exact_mod_cast s.label_range (u.hi i) (decide (i ∈ O))
  exact s.arm_balance u O j g _ id hs (product_probabilities hl.1 hp).2
    (s.arm_marginal u O j hl)

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.scaled_support
#print axioms Tight.FiniteLP.Stage.arm_balance_product
