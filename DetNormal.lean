import DetTable
import DetDR
import DetGap

/-! Verification of every kind of homogeneous LP row. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Mesh Tight.Compare Tight.Sampling Tight.LocalBound Tight.LocalMoves Tight.Greedy

variable {n : ℕ} {A : Type} [Fintype A] (s : Stage) (u : Point (Fin n))
    (c : Coupled s u A) (a : State (Fin n) (s.Color n))
    (f : Greedy.Sub n → ℝ) {M : Mat n} {test : Greedy.Sub n → Bool} {V R : ℝ}

def Covers (R : ℝ) : Prop :=
  ∀ X : s.g.Diag, s.g.candidate X →
    s.along u (s.listDet u c) f a X (coordQ X.val none) ≤ R

variable (ht : ∀ U, test U = true ↔ M.ind U) (hw : s.res u M.ind a.W)
    (hf : Submodular f) (hn : ∀ U, 0 ≤ f U) (ho : ∀ U, M.ind U → f U ≤ V)
    (hr : s.Covers u c a f R)

include ht hw hf hn ho hr in
theorem det_normal (T : Greedy.Sub n) (hT : f (T ∩ s.sparseSet u) ≤ V) (r : s.g.Normal) :
    -((s.g.kpass s.η:ℝ)*V) ≤ ev (s.g.normal r) (s.assignment u c a f R T) := by
  have hv := (hn _).trans (ho _ M.empty)
  have hz := neg_nonpos.mpr (mul_nonneg
    (show (0:ℝ) ≤ s.g.kpass s.η by exact_mod_cast (s.g.kpass_pos s.pos).le) hv)
  rcases r with ⟨b,X⟩ | ⟨b,X,i,j⟩ | ⟨X,i⟩ | ⟨X,i,b⟩ | X
  · rw [normal,Mesh.U,ev_unit]
    exact hz.trans (s.node_nonneg u c a T _ (s.bill_nn u T hn b) X)
  · rw [normal]
    split
    · next he =>
      rw [ev_sub,s.det_slope,s.det_slope]
      have hb := s.bill_test u a T (Packing.ofMat M) ht hw hf hn ho hT
        (s.rNode_bounds X).1 (s.rNode_bounds X).2 b
      have h := s.node_all_DR u c a T (s.bill_sub u T hf b) (s.bill_nn u T hn b) hw.1 hv hb
        he.1 he.2.1 he.2.2
      linarith only [h]
    rw [ev_zero]
    exact hz
  · rw [normal]
    split
    · next he =>
      simp only [Mesh.D,ev_sub,Mesh.U,ev_unit,assignment]
      exact s.gap_edge u c a T ht hw hf hn ho he
    rw [ev_zero]
    exact hz
  · cases b
    · rw [normal]
      split
      · next hp =>
        rw [ev_sub,s.det_slope,step_prev hp,Mesh.s,ev_unit]
        change -_ ≤ (s.nodeVal u c a T f X.val -
          s.nodeVal u c a T f (s.g.prev X.val i))/s.g.h - s.sDet u c a f T X i
        linarith only [s.det_backward u c a f T ht hw hf hn ho X hp]
      rw [ev_zero]
      exact hz
    rw [normal]
    split
    · next he =>
      rw [ev_sub,s.det_slope,Mesh.s,ev_unit]
      change -_ ≤ s.sDet u c a f T X i - (s.nodeVal u c a T f (s.g.step X.val i) -
        s.nodeVal u c a T f X.val)/s.g.h
      linarith only [s.det_forward u c a f T ht hw hf hn ho X he]
    rw [ev_zero]
    exact hz
  rw [normal]
  split
  · next h =>
    rw [ev_sub,ev_unit,Mesh.U,ev_unit]
    apply hz.trans
    apply sub_nonneg.mpr
    change s.nodeVal u c a T f X.val ≤ R
    rw [s.node_diag]
    exact hr X h
  rw [ev_zero]
  exact hz

include ht hw hf hn ho hr in
theorem det_fixed :
    s.FixedRows u (s.listDet u c) f a (s.gDet u c a f) (s.assignment u c a f R) V R := by
  refine ⟨s.nodePrice_support u a _ _ _,?_,?_,?_,?_,(fun T => s.node_witness u c a T f hf hn hw.1),
    fun _ => rfl,s.det_normal u c a f ht hw hf hn ho hr⟩
  · intro T j
    rw [Mesh.s,ev_unit]
    rfl
  · intro T j
    rw [Mesh.s,ev_unit]
    rfl
  · intro T X
    rw [Mesh.s,ev_unit]
    rfl
  intro T X
  rw [Mesh.D,ev_sub,Mesh.U,Mesh.U,ev_unit,ev_unit]
  exact s.node_gap u c a T f X

include ht hf hn ho hr in
theorem compare_pass (O : Greedy.Sub n) (hO : M.ind O)
    (hs : s.SparseGood u (s.listDet u c) M f V a) :
    (s.g.alpha:ℝ)*(1-4*s.η)*f (s.retained u O) ≤ R +
      (∑ i, s.dirDet u (s.listDet u c) f a (s.gDet u c a f) i *
        (Sampling.vertex O i - u.real i)) + s.η*V :=
  s.pass_of_fixed u _ f a _ _ O ht hf hn ho hO hs
    (s.det_fixed u c a f ht hs.1 hf hn ho hr)

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.det_normal
#print axioms Tight.FiniteLP.Stage.det_fixed
#print axioms Tight.FiniteLP.Stage.compare_pass
