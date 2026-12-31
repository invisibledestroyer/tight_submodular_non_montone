import DetValues
import DenseArmDR

/-! Grid diminishing returns. Only the case of two dense arms
uses the approximation guarantee. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Mesh Tight.Compare Tight.Sampling Tight.LocalBound Tight.LocalMoves
variable {n : ℕ} {A : Type} [Fintype A] (s : Stage) (u : Point (Fin n))
    (c : Coupled s u A) (a : State (Fin n) (s.Color n))
    (T : Finset (Fin n)) {f : Finset (Fin n) → ℝ} {X Z : s.g.Node}

lemma same_color {j : Fin s.g.d} {b : Bool} (X : s.g.Node) :
    s.rNode (s.g.step X (some (j,b))) = s.rNode X := by
  simp [rNode,coordQ,step_off]

lemma same_coord {j : Fin s.g.d} {b : Bool} (X : s.g.Node) :
    coordQ (s.g.step X (some (j,b))) none = coordQ X none := by
  simp [coordQ,step_off]

lemma sparse_DR (hf : Submodular f) (hw : a.W ⊆ s.sparseSet u)
    (h : X ≤ Z) (he : s.g.edge Z none) :
    let F := s.nodeVal u c a T f
    F (s.g.step Z none) - F Z ≤ F (s.g.step X none) - F X := by
  have hx := edge_of_le h he
  have hl : (coordQ X none:ℝ) ≤ coordQ Z none := by
    exact_mod_cast (show coordQ X none ≤ coordQ Z none from
      div_le_div_of_nonneg_right (by exact_mod_cast Fin.le_def.mp (h none)) s.g.m_q.le)
  have hp := s.node_prob X
  have hp' := s.node_prob (s.g.step X none)
  have hz := s.node_prob (s.g.step Z none)
  rw [s.step_b hx] at hp'
  rw [s.step_b he] at hz
  have hm (j : A) : (0:ℝ) ≤ c.w j := by exact_mod_cast c.nonneg j
  have hq : (0:ℝ) ≤ s.q := by exact_mod_cast s.q_range.1.le
  have hM : (0:ℝ) ≤ s.M := by exact_mod_cast s.M_pos.le
  have hh := curve_DR (s.fullColors n)
    (law_submod hf hm (s.denseAt u c T Z) a.W a.c) hq hM hl s.g.h_pos.le hp.1 hz.2
  have hmix := s.mixed_law u a hf hm (s.denseAt_mono u c T h)
    (fun _ _ hi => (mem_filter.mp hi).2) hw (fun _ => hp) (fun _ => hp')
    (fun _ => div_le_div_of_nonneg_right (add_le_add_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right s.g.h_pos.le) hq) _) hM)
  dsimp only
  simp only [nodeVal,s.denseAt_side u c T he,s.denseAt_side u c T hx,s.step_b he,s.step_b hx]
  apply hh.trans
  unfold curve
  linarith only [hmix]

lemma step_swap (X : s.g.Node) (j : Fin s.g.d) (b : Bool) :
    s.g.step (s.g.step X none) (some (j,b)) = s.g.step (s.g.step X (some (j,b))) none := by
  funext i
  by_cases h : i = none
  · subst i
    simp [step]
  by_cases hi : i = some (j,b)
  · subst i
    simp [step]
  rw [step_off hi,step_off h,step_off h,step_off hi]

theorem node_all_DR {V : ℝ} (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hw : a.W ⊆ s.sparseSet u) (hv : 0 ≤ V)
    (hb : ∀ D, s.armTest u a (s.rNode X) f D ≤ (s.g.Kpass:ℝ)*V)
    {i j : s.g.Axis} (hi : s.g.edge X i) (hj : s.g.edge X j)
    (he : s.g.edge (s.g.step X j) i) :
    let F := s.nodeVal u c a T f
    (F (s.g.step (s.g.step X j) i) - F (s.g.step X j))/s.g.h ≤
      (F (s.g.step X i)-F X)/s.g.h + (s.g.kpass s.η:ℝ)*V := by
  have hk := mul_nonneg (show (0:ℝ) ≤ s.g.kpass s.η by
    exact_mod_cast (s.g.kpass_pos s.pos).le) hv
  dsimp only
  rcases i with _|⟨k,b⟩
  · exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right
      (s.sparse_DR u c a T hf hw (lt_step hj).le he) s.g.h_pos.le) hk
  rcases j with _|⟨m,d⟩
  · rw [s.step_swap X k b]
    have he' : s.g.edge (s.g.step X (some (k,b))) none := by
      unfold edge
      rw [step_off (by simp : (none : s.g.Axis) ≠ some (k,b))]
      exact hj
    have h := s.sparse_DR u c a T hf hw (lt_step hi).le he'
    apply le_add_of_le_of_nonneg _ hk
    apply div_le_div_of_nonneg_right _ s.g.h_pos.le
    linarith only [h]
  simp only [s.nodeVal_eq,s.same_color]
  exact s.node_DR u a T hf hn (s.rNode_bounds X).1 hb c.approx (lt_step hj).le he

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.node_all_DR
