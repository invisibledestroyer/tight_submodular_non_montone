import DetNodes

noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Mesh Tight.Compare Tight.Sampling Tight.LocalBound Tight.LocalMoves
variable {n : ℕ} {A : Type} [Fintype A] (s : Stage) (u : Point (Fin n))
    (c : Coupled s u A) (a : State (Fin n) (s.Color n))
    (T : Finset (Fin n)) (f : Finset (Fin n) → ℝ)

lemma node_diag (X : s.g.Diag) :
    s.nodeVal u c a T f X.val = s.along u (s.listDet u c) f a X (coordQ X.val none) := by
  rw [nodeVal,s.denseAt_diag u c T X]
  rfl

lemma node_gap (X : s.g.Diag) :
    s.nodeVal u c a T (s.bill u T f true) X.val - s.nodeVal u c a T f X.val =
      s.diffDet u (s.listDet u c) f a T X := by
  rw [s.nodeVal_sum u c a T _ (Y := X) rfl,s.nodeVal_sum u c a T _ (Y := X) rfl,
    s.denseAt_diag u c T X]
  simp only [diffDet,listDet,← sum_sub_distrib,← mul_sub,mul_sum,bill,if_true]
  apply sum_congr rfl
  intro j _
  exact sum_congr rfl fun L _ => by ring

lemma node_witness (hf : Submodular f) (hn : ∀ U, 0 ≤ f U) (hw : a.W ⊆ s.sparseSet u) :
    (1-3*(s.η:ℝ))*f (s.retained u T) ≤ s.nodeVal u c a T (s.bill u T f true) s.g.corner := by
  let D := s.denseAt u c T s.g.corner
  let μ := fun j => (c.w j:ℝ)
  have hi (i) (hi : i ∈ T) (hd : s.dense (u.x i)) : 1-(s.η:ℝ) ≤ marginal μ D i := by
    rw [s.denseAt_corner u c T i hd,if_pos hi,q,Rat.cast_sub,Rat.cast_one]
    exact le_add_of_nonneg_left (by exact_mod_cast s.a_range.1.le)
  have ho (i) (hi : i ∉ T) (hd : s.dense (u.x i)) : marginal μ D i ≤ s.η := by
    rw [s.denseAt_corner u c T i hd,if_neg hi]
    exact_mod_cast s.a_range.2.le
  refine (s.fixed_witness u T a D μ hf hn hw (fun j => by unfold μ; exact_mod_cast c.nonneg j)
    (by unfold μ; exact_mod_cast c.total) (fun _ _ h => (mem_filter.mp h).2) hi ho).trans_eq ?_
  rw [s.nodeVal_sum u c a T _ (X := s.g.corner) (Y := s.g.origin) rfl]
  simp only [bill,if_true,μ,D,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro L _
  ring

lemma node_nonneg (hn : ∀ U, 0 ≤ f U) (X : s.g.Node) :
    0 ≤ s.nodeVal u c a T f X := by
  rw [s.nodeVal_eq]
  exact sum_nonneg fun j _ => mul_nonneg (show (0:ℝ) ≤ c.w j by exact_mod_cast c.nonneg j)
    (s.armTest_nonneg u a hn (s.rNode_bounds X).1 _)

lemma step_b {X : s.g.Node} (he : s.g.edge X none) :
    (coordQ (s.g.step X none) none:ℝ) = (coordQ X none:ℝ) + s.g.h := by
  simp only [coordQ,step_at he,Mesh.h,Nat.cast_add,Nat.cast_one,add_div]
  push_cast
  rfl

lemma node_prob (X : s.g.Node) :
    0 ≤ ((s.η:ℝ)+s.q*(coordQ X none:ℝ))/s.M ∧ ((s.η:ℝ)+s.q*(coordQ X none:ℝ))/s.M ≤ 1 := by
  rw [← s.rNode_cast]
  exact_mod_cast (s.rNode_bounds X).1

lemma node_tangent {X : s.g.Node} (he : s.g.edge X none) (hf : Submodular f) :
    let d := fun t => curve (s.colorList n) s.η s.q s.M
      (law f (fun j => (c.w j:ℝ)) (s.denseAt u c T X) a.W a.c) t
    let v := s.nodeVal u c a T f
    deriv d (coordQ (s.g.step X none) none) ≤ (v (s.g.step X none)-v X)/s.g.h ∧
    (v (s.g.step X none)-v X)/s.g.h ≤ deriv d (coordQ X none) := by
  have h := curve_sandwich (s.fullColors n) (law_submod hf
    (μ := fun j => (c.w j:ℝ)) (fun j => by dsimp only; exact_mod_cast c.nonneg j)
    (s.denseAt u c T X) a.W a.c)
    (q := (s.q:ℝ)) (by exact_mod_cast s.q_range.1.le) (by exact_mod_cast s.M_pos.le)
    (by rw [s.step_b he]; exact le_add_of_nonneg_right s.g.h_pos.le)
    (s.node_prob X).1 (s.node_prob (s.g.step X none)).2
  rw [show (coordQ (s.g.step X none) none:ℝ) - coordQ X none = s.g.h by
    rw [s.step_b he,add_sub_cancel_left]] at h
  dsimp only
  rw [nodeVal,nodeVal,s.denseAt_side u c T he,le_div_iff₀ s.g.h_pos,div_le_iff₀ s.g.h_pos,
    mul_comm _ s.g.h,mul_comm _ s.g.h]
  exact h

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.node_gap
#print axioms Tight.FiniteLP.Stage.node_witness
#print axioms Tight.FiniteLP.Stage.node_tangent
