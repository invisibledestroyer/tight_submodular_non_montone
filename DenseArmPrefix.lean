import Prefix

/-! One nested coupling produces a common prefix chain, independently of the unknown arm. -/
namespace Tight.DenseArm
open Finset Compare
variable {I Ω : Type} [DecidableEq I]

/-- Background B and newly activated bits N are fixed at the same outcome.
    Overlap is harmless. -/
def nested (B N U : Finset I) := B ∪ (N ∩ U)

lemma nested_submod {f : Finset I → ℝ} (hf : Submodular f) (B N : Finset I) :
    Submodular (fun U => f (nested B N U)) := by
  intro U T
  have hu : nested B N (U ∪ T) = nested B N U ∪ nested B N T := by
    ext i
    simp only [nested,mem_union,mem_inter]
    tauto
  have hi : nested B N (U ∩ T) = nested B N U ∩ nested B N T := by
    ext i
    simp only [nested,mem_union,mem_inter]
    tauto
  simp only [hu,hi]
  exact hf _ _

/-- Equivalent formulation using a per-outcome law at all recombinations. -/
lemma nested_law [Fintype Ω] {f : Finset I → ℝ} (hf : Submodular f)
    (Y : Ω → Finset I → Finset I) (hY : ∀ o i U, i ∈ Y o U ↔
      i ∈ Y o ∅ ∨ i ∈ Y o {i} ∧ i ∈ U)
    (μ : Ω → ℝ) (hμ : ∀ o, 0 ≤ μ o) :
    Submodular (fun U => ∑ o, μ o * f (Y o U)) := by
  intro U T
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun o _ => ?_
  rw [← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hμ o)
  have hu : Y o (U ∪ T) = Y o U ∪ Y o T := by
    ext i
    rw [mem_union,hY o i (U ∪ T),hY o i U,hY o i T,mem_union]
    tauto
  have hi : Y o (U ∩ T) = Y o U ∩ Y o T := by
    ext i
    rw [mem_inter,hY o i (U ∩ T),hY o i U,hY o i T,mem_inter]
    tauto
  rw [hu,hi]
  exact hf _ _

/-- Prefix increment of i along l. The function is zero off l. -/
def price {R : Type} [Zero R] [Sub R] (k : Finset I → R) :
    Finset I → List I → I → R
  | _, [], _ => 0
  | A, j::l, i => if j = i then k (insert j A) - k A else price k (insert j A) l i

lemma price_zero {R : Type} [Zero R] [Sub R] (k : Finset I → R)
    (A : Finset I) {l : List I} {i : I} (hi : i ∉ l) : price k A l i = 0 := by
  induction l generalizing A with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨hne,ht⟩ := not_or.mp (List.mem_cons.not.mp hi)
    rw [price,if_neg (Ne.symm hne),ih _ ht]

lemma prefix_congr {k : Finset I → ℝ} {l : List I} {A : Finset I}
    {g g' : I → ℝ} (hg : PrefixGains k g A l) (h : ∀ i ∈ l, g i = g' i) :
    PrefixGains k g' A l := by
  induction l generalizing A with
  | nil => trivial
  | cons j l ih =>
    rw [PrefixGains] at hg ⊢
    exact ⟨hg.1,(h _ List.mem_cons_self).symm.trans hg.2.1,
      ih hg.2.2 (fun i hi => h i (List.mem_cons_of_mem _ hi))⟩

lemma prefix_price (k : Finset I → ℝ) (A : Finset I)
    {l : List I} (hl : l.Nodup) : PrefixGains k (price k A l) A l := by
  induction l generalizing A with
  | nil => trivial
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    rw [PrefixGains]
    refine ⟨by simpa,by simp [price],prefix_congr (ih _ hl) ?_⟩
    intro i hi
    have h : j ≠ i := by rintro rfl; contradiction
    simp only [price,h,if_false]

def scaled {R : Type} [Zero R] [Sub R] [Div R] (k : Finset I → R) (γ : R)
    (l : List I) (i : I) := price k ∅ l i / γ

/-- Formula (6.5), for every subset of the same class with the same chain. -/
theorem sandwich {k : Finset I → ℝ} (hk : Submodular k) {γ : ℝ} (hγ : 0 < γ)
    {l : List I} (hl : l.Nodup) (U : Finset I) (hU : U ⊆ l.toFinset) :
    (k l.toFinset - k (l.toFinset \ U))/γ ≤ (∑ i ∈ U, scaled k γ l i) ∧
    (∑ i ∈ U, scaled k γ l i) ≤ (k U - k ∅)/γ := by
  obtain ⟨a,b⟩ := prefix_sandwich hk (prefix_price k ∅ hl) U hU
  unfold scaled
  have he : (∑ i ∈ U, price k ∅ l i / γ) = (∑ i ∈ U, price k ∅ l i) / γ := by
    simp only [div_eq_mul_inv,sum_mul]
  rw [he]
  exact ⟨div_le_div_of_nonneg_right a hγ.le,div_le_div_of_nonneg_right b hγ.le⟩

end Tight.DenseArm
#print axioms Tight.DenseArm.nested_law
#print axioms Tight.DenseArm.sandwich
