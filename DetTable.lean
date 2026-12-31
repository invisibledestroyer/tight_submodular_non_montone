import DetValues
import DenseArmRows

/-! The complete grid assignment and the two diagonal slope inequalities. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Mesh Tight.Compare Tight.Sampling Tight.LocalBound Tight.LocalMoves Tight.Greedy
variable {n : ℕ} {A : Type} [Fintype A] (s : Stage) (u : Point (Fin n))
    (c : Coupled s u A) (a : State (Fin n) (s.Color n))
    (f : Greedy.Sub n → ℝ) (T : Greedy.Sub n)

def gDet := s.nodePrice u a f (fun j => (c.w j:ℝ)) c.Y

def sDet (X : s.g.Diag) : s.g.Axis → ℝ
  | none => s.sbDet u (s.listDet u c) f a X
  | some (j,b) => ∑ i ∈ s.nodeArm u T j b, s.gDet u c a f (X,j) i

def assignment (R : ℝ) (T : Greedy.Sub n) : s.g.Var → ℝ
  | none => R
  | some (.inl (b,X)) => s.nodeVal u c a T (s.bill u T f b) X
  | some (.inr (X,i)) => s.sDet u c a f T X i

lemma det_slope (R : ℝ) (b : Bool) (X : s.g.Node) (i : s.g.Axis) :
    ev (s.g.slope b X i) (s.assignment u c a f R T) =
      (s.nodeVal u c a T (s.bill u T f b) (s.g.step X i) -
        s.nodeVal u c a T (s.bill u T f b) X) / s.g.h := by
  simp only [Mesh.slope,ev_smul,ev_sub,Mesh.U,ev_unit,assignment,Mesh.h,Rat.cast_natCast]
  rw [div_div_eq_mul_div,div_one,mul_comm]

variable {M : Mat n} {test : Greedy.Sub n → Bool} {V : ℝ}
    (ht : ∀ U, test U = true ↔ M.ind U) (hw : s.res u M.ind a.W)
    (hf : Submodular f) (hn : ∀ U, 0 ≤ f U) (ho : ∀ U, M.ind U → f U ≤ V)

include ht hw hf hn ho in
lemma det_forward (X : s.g.Diag) {i : s.g.Axis} (he : s.g.edge X.val i) :
    (s.nodeVal u c a T f (s.g.step X.val i) - s.nodeVal u c a T f X.val) / s.g.h ≤
      s.sDet u c a f T X i + (s.g.kpass s.η:ℝ)*V := by
  rcases i with _|⟨j,b⟩
  · have h := (s.node_tangent u c a T f he hf).2
    rw [s.denseAt_diag u c T X] at h
    exact le_add_of_le_of_nonneg h (mul_nonneg (by exact_mod_cast (s.g.kpass_pos s.pos).le)
      ((hn _).trans (ho _ M.empty)))
  have hm (j : A) : (0:ℝ) ≤ c.w j := by exact_mod_cast c.nonneg j
  have hr : s.rNode (s.g.step X.val (some (j,b))) = s.colorProb X := by
    simp [rNode,colorProb,colorTime,coordQ,step_off]
  rw [s.nodeVal_eq,s.nodeVal_eq,hr]
  exact s.node_lower u a T (Packing.ofMat M) ht hw hf hn ho hm c.nested c.approx X he

include ht hw hf hn ho in
lemma det_backward (X : s.g.Diag) {i : s.g.Axis} (hp : 0 < (X.val i).val) :
    s.sDet u c a f T X i ≤
      (s.nodeVal u c a T f X.val - s.nodeVal u c a T f (s.g.prev X.val i)) / s.g.h +
        (s.g.kpass s.η:ℝ)*V := by
  rcases i with _|⟨j,b⟩
  · have h := (s.node_tangent u c a T f (edge_prev hp) hf).1
    have he := s.denseAt_side u c T (edge_prev hp)
    rw [step_prev hp,s.denseAt_diag u c T X] at he
    rw [step_prev hp,← he] at h
    exact le_add_of_le_of_nonneg h (mul_nonneg (by exact_mod_cast (s.g.kpass_pos s.pos).le)
      ((hn _).trans (ho _ M.empty)))
  have hm (j : A) : (0:ℝ) ≤ c.w j := by exact_mod_cast c.nonneg j
  have hr : s.rNode (s.g.prev X.val (some (j,b))) = s.colorProb X := by
    simp [rNode,colorProb,colorTime,coordQ,prev_off]
  rw [s.nodeVal_eq,s.nodeVal_eq,hr]
  exact s.node_upper u a T (Packing.ofMat M) ht hw hf hn ho hm c.nested c.approx X hp

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.det_forward
#print axioms Tight.FiniteLP.Stage.det_backward
