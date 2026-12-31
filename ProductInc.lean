import ProductGrad

noncomputable section
namespace Tight.Sampling
open Finset Tight.Compare
variable {I : Type} [DecidableEq I] {f : Finset I → ℝ}
    {l : List I} {x y u v : I → ℝ} {i : I}

def splice (x y : I → ℝ) (s : Finset I) (i : I) := if i ∈ s then y i else x i

lemma splice_prob (hx : ProbVec x) (hy : ProbVec y) (s : Finset I) :
    ProbVec (splice x y s) := by
  intro i
  unfold splice
  split
  · exact hy i
  exact hx i

lemma splice_mono (hx : x ≤ u) (hy : y ≤ v) (s : Finset I) :
    splice x y s ≤ splice u v s := by
  intro i
  unfold splice
  split
  · exact hy i
  exact hx i

lemma splice_between (h : x ≤ y) (s : Finset I) : x ≤ splice x y s ∧ splice x y s ≤ y := by
  constructor <;> intro i <;> unfold splice <;> split <;> first | exact h i | exact le_rfl

lemma splice_delta (hl : Full l) (f : Finset I → ℝ) (x y : I → ℝ) {s : Finset I} (hi : i ∉ s) :
    draw l (splice x y (insert i s)) f - draw l (splice x y s) f =
      (y i - x i) * partialValue l f (splice x y s) i := by
  have he : splice x y (insert i s) = Function.update (splice x y s) i (y i) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [splice]
    simp [splice,h]
  rw [he,draw_affine hl]
  simp only [show splice x y s i = x i from if_neg hi]

lemma splice_tangent (hl : Full l) (hf : Submodular f) (hx : ProbVec x) (hy : ProbVec y)
    (hxy : x ≤ y) (s : Finset I) :
    (∑ i ∈ s, (y i-x i)*partialValue l f y i) ≤ draw l (splice x y s) f - draw l x f ∧
    draw l (splice x y s) f - draw l x f ≤ ∑ i ∈ s, (y i-x i)*partialValue l f x i := by
  induction s using Finset.induction_on with
  | empty =>
    have h : splice x y ∅ = x := by ext; simp [splice]
    simp [h]
  | @insert i s hi ih =>
    obtain ⟨h₁,h₂⟩ := splice_between hxy s
    have hm := splice_prob hx hy s
    have h₃ := mul_le_mul_of_nonneg_left (partial_anti hl hf hx hm h₁ i) (sub_nonneg.mpr (hxy i))
    have h₄ := mul_le_mul_of_nonneg_left (partial_anti hl hf hm hy h₂ i) (sub_nonneg.mpr (hxy i))
    rw [sum_insert hi,sum_insert hi]
    have he := splice_delta hl f x y hi
    constructor <;> linarith only [ih.1,ih.2,h₃,h₄,he]

lemma splice_DR (hl : Full l) (hf : Submodular f)
    (hx : ProbVec x) (hy : ProbVec y) (hu : ProbVec u) (hv : ProbVec v)
    (hxy : x ≤ y) (hxu : x ≤ u) (hyv : y ≤ v) (he : ∀ i, v i-u i = y i-x i)
    (s : Finset I) :
    draw l (splice u v s) f - draw l u f ≤ draw l (splice x y s) f - draw l x f := by
  induction s using Finset.induction_on with
  | empty =>
    have h (z t : I → ℝ) : splice z t ∅ = z := by ext; simp [splice]
    simp [h]
  | @insert i s hi ih =>
    have h := partial_anti hl hf (splice_prob hx hy s) (splice_prob hu hv s)
      (splice_mono hxu hyv s) i
    have h₁ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hxy i))
    have h₂ := splice_delta hl f u v hi
    rw [he i] at h₂
    linarith only [splice_delta hl f x y hi,h₂,h₁,ih]

variable [Fintype I]

lemma splice_all (x y : I → ℝ) : splice x y univ = y := by ext; simp [splice]

theorem draw_tangent (hl : Full l) (hf : Submodular f) (hx : ProbVec x) (hy : ProbVec y)
    (hxy : x ≤ y) :
    (∑ i, (y i-x i)*partialValue l f y i) ≤ draw l y f - draw l x f ∧
    draw l y f - draw l x f ≤ ∑ i, (y i-x i)*partialValue l f x i := by
  simpa only [splice_all] using splice_tangent hl hf hx hy hxy univ

theorem draw_DR (hl : Full l) (hf : Submodular f)
    (hx : ProbVec x) (hy : ProbVec y) (hu : ProbVec u) (hv : ProbVec v)
    (hxy : x ≤ y) (hxu : x ≤ u) (hyv : y ≤ v) (he : ∀ i, v i-u i = y i-x i) :
    draw l v f - draw l u f ≤ draw l y f - draw l x f := by
  simpa only [splice_all] using splice_DR hl hf hx hy hu hv hxy hxu hyv he univ

end Tight.Sampling
#print axioms Tight.Sampling.draw_DR
#print axioms Tight.Sampling.draw_tangent
