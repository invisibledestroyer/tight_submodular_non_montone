import Sampling

/-! Monotone comparisons for the actual product draws of §§6--7. -/
noncomputable section
namespace Tight.Sampling
open Finset Tight.Compare
variable {I : Type} [DecidableEq I] {f : Finset I → ℝ}
    {l : List I} {x y : I → ℝ} {i : I}

def ProbVec (x : I → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1
def Full (l : List I) := l.Nodup ∧ ∀ i : I, i ∈ l

lemma draw_nonneg (hn : ∀ U, 0 ≤ f U) (hx : ProbVec x) : 0 ≤ draw l x f := by
  have h := draw_mono (l := l) (f := fun _ => 0) hx hn
  rwa [draw_const] at h

lemma trial_anti (hf : Antitone f) (i : I) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) :
    Antitone (trial p i f) := by
  intro A B h
  exact add_le_add (mul_le_mul_of_nonneg_left (hf h) (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left (hf (insert_subset_insert i h)) hp.1)

lemma draw_anti (hf : Antitone f) (hx : ProbVec x) (hy : ProbVec y) (hxy : x ≤ y) :
    draw l y f ≤ draw l x f := by
  induction l generalizing f with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [draw,draw]
    apply (ih (trial_anti hf i (hy i))).trans
    apply draw_mono hx
    intro U
    have ht := hf (show U ≤ insert i U from subset_insert _ _)
    unfold trial
    linarith only [mul_nonneg (sub_nonneg.mpr (hxy i)) (sub_nonneg.mpr ht)]

lemma gain_anti (hf : Submodular f) (i : I) : Antitone (gain f i) := by
  intro A B hab
  have hs : A.erase i ⊆ B.erase i := erase_subset_erase i hab
  have hu : insert i (A.erase i) ∪ B.erase i = insert i (B.erase i) := by
    rw [insert_union,union_eq_right.mpr hs]
  have hi : insert i (A.erase i) ∩ B.erase i = A.erase i := by
    ext j
    simp only [mem_inter,mem_insert,mem_erase]
    have hj : j ∈ A → j ∈ B := fun h => hab h
    tauto
  have h := hf (insert i (A.erase i)) (B.erase i)
  rw [hu,hi] at h
  unfold gain
  linarith only [h]

lemma partial_anti (hl : Full l) (hf : Submodular f) (hx : ProbVec x)
    (hy : ProbVec y) (hxy : x ≤ y) (i : I) : partialValue l f y i ≤ partialValue l f x i := by
  rw [← draw_gain hl.1 (hl.2 i),← draw_gain hl.1 (hl.2 i)]
  exact draw_anti (gain_anti hf i) hx hy hxy

lemma draw_affine (hl : Full l) (f : Finset I → ℝ) (x : I → ℝ) (i : I) (t : ℝ) :
    draw l (Function.update x i t) f - draw l x f = (t - x i) * partialValue l f x i := by
  have h (a : ℝ) : draw l (Function.update x i a) f =
      (1-a)*draw (l.erase i) x f + a*draw (l.erase i) x (fun S => f (insert i S)) := by
    rw [draw_update hl.1 (hl.2 i)]
    exact draw_linear (f := f) (g := fun S => f (insert i S)) _ _
  have hx := h (x i)
  rw [Function.update_eq_self] at hx
  rw [partialValue,h,h,h,hx]
  ring

lemma marginal_mean [Fintype I] (hl : Full l) (x : I → ℝ) (i : I) :
    marginal (mass l x) id i = x i := by
  let φ : Finset I → ℝ := fun S => if i ∈ S then 1 else 0
  have h : draw l x φ = x i := by
    rw [draw_order (List.perm_cons_erase (hl.2 i)),draw]
    refine (draw_excludes (g := fun _ => x i) hl.1.not_mem_erase ?_).trans (draw_const _)
    intro U hu
    simp [trial,φ,hu]
  have he := product_law (z := x) hl.1 φ
  simpa [marginal,φ,mul_ite] using he.trans h

end Tight.Sampling
#print axioms Tight.Sampling.partial_anti
#print axioms Tight.Sampling.draw_affine
#print axioms Tight.Sampling.marginal_mean
