import DenseArmCoupling

/-! Both grid functions use the same test. The upper one prices a fixed
addition to the sampled set, with coefficient q. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Tight.Sampling Tight.LocalBound Tight.LocalMoves Tight.Compare
variable {n : ℕ} {Ω : Type} [Fintype Ω] (s : Stage) (u : Point (Fin n))
    (a : State (Fin n) (s.Color n)) (T : Finset (Fin n))
    {f : Finset (Fin n) → ℝ} {V : ℝ} {P : Finset (Fin n) → Prop}
    {test : Finset (Fin n) → Bool}

def bill (f : Finset (Fin n) → ℝ) (b : Bool) (Z : Finset (Fin n)) :=
  if b then (1-(s.q:ℝ))*f Z + (s.q:ℝ)*f (Z ∪ (T ∩ s.sparseSet u)) else f Z

lemma bill_nn (hn : ∀ U, 0 ≤ f U) (b : Bool) (Z : Finset (Fin n)) :
    0 ≤ s.bill u T f b Z := by
  cases b
  · exact hn _
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast s.q_range.2.le)) (hn _))
    (mul_nonneg (by exact_mod_cast s.q_range.1.le) (hn _))

lemma bill_sub (hf : Submodular f) (b : Bool) : Submodular (s.bill u T f b) := by
  cases b
  · exact hf
  intro U W
  let Z := T ∩ s.sparseSet u
  have hh := hf (U ∪ Z) (W ∪ Z)
  rw [show U ∪ Z ∪ (W ∪ Z) = (U ∪ W) ∪ Z by ext; simp only [mem_union]; tauto,
    show (U ∪ Z) ∩ (W ∪ Z) = (U ∩ W) ∪ Z by ext; simp only [mem_union,mem_inter]; tauto] at hh
  have hq : (0:ℝ) ≤ s.q := by exact_mod_cast s.q_range.1.le
  have hq' : (s.q:ℝ) ≤ 1 := by exact_mod_cast s.q_range.2.le
  simp only [bill,if_true]
  unfold Z at hh
  linarith only [mul_le_mul_of_nonneg_left hh hq,
    mul_le_mul_of_nonneg_left (hf U W) (sub_nonneg.mpr hq')]

lemma bill_test (M : Packing.Independent P) (ht : ∀ Y, test Y = true ↔ P Y)
    (hw : s.res u P a.W) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U) (ho : ∀ U, P U → f U ≤ V)
    (hT : f (T ∩ s.sparseSet u) ≤ V) {r : ℚ} (hr : 0 ≤ r ∧ r ≤ 1)
    (hu : r ≤ (s.g.L:ℚ)/s.M) (b : Bool) (D : Finset (Fin n)) :
    s.armTest u a r (s.bill u T f b) D ≤ (s.g.Kpass:ℝ)*V := by
  have hv := (hn _).trans (ho _ M.empty)
  have hq : (0:ℝ) ≤ s.q := by exact_mod_cast s.q_range.1.le
  have hq' : (s.q:ℝ) ≤ 1 := by exact_mod_cast s.q_range.2.le
  have h (Z) : s.bill u T f b Z ≤ 1 * f Z + 1 * V := by
    cases b
    · simpa only [bill,Bool.false_eq_true,if_false,one_mul] using le_add_of_nonneg_right
        (a := f Z) hv
    have h' : f (Z ∪ (T ∩ s.sparseSet u)) ≤ f Z + V := by
      linarith only [hf Z (T ∩ s.sparseSet u),hn (Z ∩ (T ∩ s.sparseSet u)),hT]
    simp only [bill,if_true]
    linarith only [mul_le_mul_of_nonneg_left h' hq,mul_le_of_le_one_left hv hq']
  have he := s.armTest_bound u a M ht hw hf hn ho hr hu D
  let g := payoff f (D.filter (fun i => s.dense (u.x i))) a.W a.c
  apply le_trans (b := draw (s.colorList n) (fun _ => (r:ℝ)) (fun O => 1*g O + 1*V))
  · exact draw_mono (fun _ => by exact_mod_cast hr) (fun O => h _)
  rw [draw_linear (f := g) (g := fun _ => V),draw_const]
  change 1*s.armTest u a r f D + 1*V ≤ _
  linarith only [he]

lemma bill_law (μ : Ω → ℝ) (D : Ω → Finset (Fin n)) (f : Finset (Fin n) → ℝ)
    (l : List (s.Color n)) (x : s.Color n → ℝ) :
    draw l x (law (s.bill u T f true) μ D a.W a.c) =
      (1-(s.q:ℝ))*draw l x (law f μ D a.W a.c) +
      (s.q:ℝ)*draw l x (added f μ D a.W a.c (T ∩ s.sparseSet u)) := by
  rw [← draw_linear]
  congr 1
  funext O
  simp only [law,added,payoff,sample_add,bill,if_true,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

lemma mixed_law {μ : Ω → ℝ} {D E : Ω → Finset (Fin n)}
    (hf : Submodular f) (hm : ∀ j, 0 ≤ μ j) (h : ∀ j, D j ⊆ E j)
    (he : ∀ j i, i ∈ E j → s.dense (u.x i)) (hw : a.W ⊆ s.sparseSet u)
    {x y : s.Color n → ℝ} (hx : ProbVec x) (hy : ProbVec y) (hxy : x ≤ y) :
    draw (s.colorList n) y (law f μ E a.W a.c) - draw (s.colorList n) y (law f μ D a.W a.c) ≤
    draw (s.colorList n) x (law f μ E a.W a.c) - draw (s.colorList n) x (law f μ D a.W a.c) := by
  have ha : Antitone (fun O => law f μ E a.W a.c O - law f μ D a.W a.c O) := by
    intro O U hu
    simp only [law,payoff,sample,← sum_sub_distrib,← mul_sub]
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hm j)
    let B (Z) := a.W.filter (fun i => a.c i ∈ (Z : Finset (s.Color n)))
    have hs : B O ⊆ B U := fun i hi => mem_filter.mpr
      ⟨(mem_filter.mp hi).1,hu (mem_filter.mp hi).2⟩
    have hm' : Disjoint ((D j ∪ B U) \ (D j ∪ B O)) (E j) := by
      apply disjoint_left.mpr
      intro i hi hi'
      have hbi := (mem_union.mp (mem_sdiff.mp hi).1).resolve_left fun h' =>
        (mem_sdiff.mp hi).2 (mem_union_left _ h')
      exact s.exclusive (mem_filter.mp (hw (mem_filter.mp hbi).1)).2 (he j i hi')
    have hh := dense_loss hf (union_subset_union (Finset.Subset.refl (D j)) hs) hm'
    rw [union_right_comm,union_eq_right.mpr (h j),union_right_comm (D j),
      union_eq_right.mpr (h j)] at hh
    exact hh
  have hh := draw_anti (l := s.colorList n) ha hx hy hxy
  have heq (z : s.Color n → ℝ) (g k : Finset (s.Color n) → ℝ) :
      draw (s.colorList n) z (fun O => g O - k O) =
      draw (s.colorList n) z g - draw (s.colorList n) z k := by
    simpa only [one_mul,neg_one_mul,← sub_eq_add_neg] using
      draw_linear (l := s.colorList n) (z := z) (f := g) (g := k) 1 (-1)
  rwa [heq,heq] at hh
end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.mixed_law
#print axioms Tight.FiniteLP.Stage.bill_test
