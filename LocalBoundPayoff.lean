import LocalBoundSlope
import ProductInc

/-! Applying the sparse color map before and after adjoining the comparison set. -/
noncomputable section
namespace Tight.LocalBound
open Finset Compare Sampling
variable {I C Ω : Type} [DecidableEq I] [DecidableEq C]
    {f : Finset I → ℝ}

lemma sample_union (D W : Finset I) (c : I → C) (O O' : Finset C) :
    sample D W c (O ∪ O') = sample D W c O ∪ sample D W c O' := by
  ext i
  simp only [sample, mem_union, mem_filter]
  tauto

lemma sample_inter (D W : Finset I) (c : I → C) (O O' : Finset C) :
    sample D W c (O ∩ O') = sample D W c O ∩ sample D W c O' := by
  ext i
  simp only [sample, mem_union, mem_inter, mem_filter]
  tauto

lemma sample_add (D W : Finset I) (c : I → C) (O : Finset C) (T : Finset I) :
    sample (D ∪ T) W c O = sample D W c O ∪ T := by
  unfold sample
  exact union_right_comm _ _ _

lemma sample_bit (D W : Finset I) (c : I → C) (O : Finset C) (k : C) :
    sample D W c (insert k O) = sample D W c O ∪ W.filter (fun i => c i = k) := by
  ext i
  simp only [sample, mem_union, mem_filter, mem_insert]
  tauto

theorem payoff_submod (hf : Submodular f) (D W : Finset I) (c : I → C) :
    Submodular (payoff f D W c) := by
  intro O O'
  simp only [payoff,sample_union,sample_inter]
  exact hf _ _

/-- The loss of one open-color increment after adjoining T is
at least the increment of the portion of that color contained in T. -/
lemma open_loss (hf : Submodular f) (Z T B : Finset I) :
    f (Z ∪ (B ∩ T)) - f Z ≤
    (f (Z ∪ B) - f Z) - (f (Z ∪ T ∪ B) - f (Z ∪ T)) := by
  have hu : Z ∪ B ∪ (Z ∪ T) = Z ∪ T ∪ B := by
    ext i
    simp only [mem_union]
    tauto
  have hi : (Z ∪ B) ∩ (Z ∪ T) = Z ∪ (B ∩ T) := by
    ext i
    simp only [mem_union,mem_inter]
    tauto
  have h := hf (Z ∪ B) (Z ∪ T)
  rw [hu,hi] at h
  linarith only [h]

def openSum [Fintype C] (g : Finset C → ℝ) (O : Finset C) :=
  ∑ k, (g (insert k O) - g O)

/-- The same dense outcome and openings are used in both color sums. -/
theorem open_loss_sum [Fintype C] (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (D W : Finset I) (c : I → C) (T : Finset I) (O : Finset C) :
    openSum (payoff f (D ∪ T) W c) O - openSum (payoff f D W c) O ≤
      payoff f D W c O := by
  let Z := sample D W c O
  have h₁ : -(f Z) ≤
      ∑ k : C, (f (Z ∪ ((W.filter (fun i => c i = k)) ∩ T)) - f Z) := by
    have ht := singleton_gains (payoff_submod hf Z (W ∩ T) c) ∅ univ
    have hs : sample Z (W ∩ T) c ∅ = Z := by simp [sample]
    have hsingle k : sample Z (W ∩ T) c (insert k ∅) =
        Z ∪ ((W.filter (fun i => c i = k)) ∩ T) := by
      ext i
      simp only [sample,mem_union,mem_filter,mem_inter,mem_insert,notMem_empty]
      tauto
    simp only [payoff,hs,hsingle,empty_union] at ht
    exact (neg_le_sub_iff_le_add.mpr (by linarith only [hn (sample Z (W ∩ T) c univ)])).trans ht
  have h₂ :
      -f Z ≤ openSum (payoff f D W c) O - openSum (payoff f (D ∪ T) W c) O := by
    apply h₁.trans
    rw [openSum,openSum,← sum_sub_distrib]
    apply sum_le_sum
    intro k _
    simp only [payoff,sample_bit,sample_add]
    exact open_loss hf Z T _
  unfold Z at h₂
  unfold payoff at *
  linarith only [h₂]

variable [Fintype Ω] {μ : Ω → ℝ}
def law (f : Finset I → ℝ) (μ : Ω → ℝ) (D : Ω → Finset I)
    (W : Finset I) (c : I → C) (O : Finset C) : ℝ :=
  ∑ o, μ o * payoff f (D o) W c O

def added (f : Finset I → ℝ) (μ : Ω → ℝ) (D : Ω → Finset I)
    (W : Finset I) (c : I → C) (T : Finset I) :=
  law f μ (fun o => D o ∪ T) W c

theorem law_submod (hf : Submodular f) (hw : ∀ o, 0 ≤ μ o)
    (D : Ω → Finset I) (W : Finset I) (c : I → C) :
    Submodular (law f μ D W c) := by
  intro O O'
  unfold law
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun o _ => ?_
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (payoff_submod hf _ _ _ O O') (hw o)

lemma open_law [Fintype C] (f : Finset I → ℝ) (μ : Ω → ℝ)
    (D : Ω → Finset I) (W : Finset I) (c : I → C) (O : Finset C) :
    openSum (law f μ D W c) O = ∑ o, μ o * openSum (payoff f (D o) W c) O := by
  simp only [openSum,law,← sum_sub_distrib,mul_sum,mul_sub]
  rw [sum_comm]

theorem open_law_bound [Fintype C] (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hw : ∀ o, 0 ≤ μ o) (D : Ω → Finset I) (W : Finset I) (c : I → C)
    (T : Finset I) (O : Finset C) :
    openSum (added f μ D W c T) O - openSum (law f μ D W c) O ≤
      law f μ D W c O := by
  rw [added,open_law,open_law,← sum_sub_distrib]
  refine sum_le_sum fun o _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (open_loss_sum hf hn _ _ _ _ _) (hw o)

theorem law_draw (f : Finset I → ℝ) (μ : Ω → ℝ)
    (D : Ω → Finset I) (W : Finset I) (c : I → C) (l : List C) (x : C → ℝ) :
    draw l x (law f μ D W c) = ∑ o, μ o * draw l x (payoff f (D o) W c) := by
  rw [show law f μ D W c = fun O => ∑ o, μ o * payoff f (D o) W c O from rfl,
    draw_sum (fun o O => μ o * payoff f (D o) W c O)]
  exact sum_congr rfl fun o _ => draw_scalar _

/-- The gain of a fixed sparse set T decreases under dense increases. -/
lemma dense_loss (hf : Submodular f) {A B T : Finset I} (hs : A ⊆ B)
    (ht : Disjoint (B \ A) T) : f (B ∪ T)-f B ≤ f (A ∪ T)-f A := by
  have hu : (A ∪ T) ∪ B = B ∪ T := by
    rw [union_right_comm,union_eq_right.mpr hs]
  have hi : (A ∪ T) ∩ B = A := by
    ext i
    simp only [mem_union,mem_inter]
    constructor
    · rintro ⟨hi | hi,hb⟩
      · exact hi
      by_contra hn
      exact disjoint_left.mp ht (mem_sdiff.mpr ⟨hb,hn⟩) hi
    exact fun h => ⟨Or.inl h,hs h⟩
  have h := hf (A ∪ T) B
  rw [hu,hi] at h
  linarith only [h]

lemma dense_law (hf : Submodular f) (hw : ∀ o, 0 ≤ μ o)
    {A B : Ω → Finset I} (W : Finset I) (c : I → C) (T : Finset I)
    (hs : ∀ o, A o ⊆ B o) (ht : ∀ o, Disjoint (B o \ A o) T) (O : Finset C) :
    added f μ B W c T O - law f μ B W c O ≤
    added f μ A W c T O - law f μ A W c O := by
  simp only [added,law,← sum_sub_distrib]
  refine sum_le_sum fun o _ => ?_
  simp only [payoff,sample_add,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hw o)
  apply dense_loss hf (union_subset_union (hs o) (Finset.Subset.refl _))
  refine disjoint_left.mpr fun i hi hit => ?_
  obtain ⟨hi₁,hi₂⟩ := mem_sdiff.mp hi
  have ht' : i ∈ B o := (mem_union.mp hi₁).resolve_right fun h => hi₂ (mem_union_right _ h)
  exact disjoint_left.mp (ht o) (mem_sdiff.mpr ⟨ht',fun h => hi₂ (mem_union_left _ h)⟩) hit

end Tight.LocalBound
#print axioms Tight.LocalBound.law_submod
#print axioms Tight.LocalBound.open_law_bound
#print axioms Tight.LocalBound.dense_law
