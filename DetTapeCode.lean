import DetBundle
import DetIndependent
import DenseArmRational

/-! Finite deterministic implementation using rational thresholds. The
common sample space has exactly levelDen^n tapes. This implements exact
expectations and does not assert that this cardinality is polynomial. -/
namespace Tight.FiniteLP.Stage
open Finset Tight.ThresholdLaw Tight.Exec Tight.Exec.DetOuter Tight.LocalMoves
variable (s : Stage) {n : ℕ} (u : Point (Fin n)) {R : Type}

def diagQ (X : s.g.Diag) (i : Fin n) : ℚ :=
  if s.dense (u.x i) then s.denseRate (Mesh.coordQ X.val (some (s.idx (u.x i),true)))
  else 0

def tapeDense : s.DenseList u (s.Tapes n) where
  prob _ := ThresholdLaw.weight
  set X o := (pickQ (s.diagQ u X) o).filter (fun i => s.dense (u.x i))
  nn _ := ThresholdLaw.weight_nn
  total _ := weight_total s.levelDen_pos
  dense _ _ _ hi := (mem_filter.mp hi).2

lemma tapeDense_eq : s.tapeDense u = s.listDet u (s.independentCoupled u) := by
  have hr (X : s.g.Diag) : (fun i => (s.diagQ u X i:ℝ)) = s.nodeRate u ∅ X.val := by
    funext i
    simp only [diagQ,apply_ite Rat.cast,Rat.cast_zero,nodeRate,Mesh.coord_pair X]
  have he (X : s.g.Diag) :
      (fun o : s.Tapes n => (pickQ (s.diagQ u X) o).filter (fun i => s.dense (u.x i))) =
        s.denseAt u (s.independentCoupled u) ∅ X.val := by
    funext o
    rw [pickQ_eq,hr]
    rfl
  unfold tapeDense listDet
  congr 1
  exact funext he

def tapePass [Field R] (rel : R → R → Bool) (n : ℕ) : CompareCode R n := fun u B =>
  (s.selectSparse u (s.tapeDense u) rel B).bind fun a =>
  (s.nodePricesQ u a (fun x o => pickQ x (o : s.Tapes n)) ThresholdLaw.weight).bind fun g =>
  (s.queryDir u (s.tapeDense u) a g).bind fun r =>
  (s.bestDiag u (s.tapeDense u) a rel).bind fun I =>
    .done (I,r)

def tapeLimits : Limits where
  scale := s.D
  charge w n :=
    let t := Fintype.card (s.Tapes n)
    s.tableCost w n t + (s.nodePricesCost n t w +
      (s.dirCost w n t + s.bestDiagCost n t n w))

noncomputable def tapeData : Data s s.Tapes :=
  allDiags (fun _ u => s.independentCoupled u) (fun _ u X _ => s.independent_assoc u X)

lemma tapePass_eq : s.tapePass realLE = s.tapeData.code := by
  funext n u B
  have hh (a : State (Fin n) (s.Color n)) :
      (s.nodePricesQ u a (fun x o => pickQ x (o : s.Tapes n)) ThresholdLaw.weight :
        Prog (Fin n) ℝ _) = s.nodePricesProg u (s.independentCoupled u) a := by
    have h : (fun j U => fun o : s.Tapes n => pickQ (s.nodeProbeQ u j U) o) =
        s.nodeInput u (s.independentCoupled u) := by
      funext j U o
      rw [pickQ_eq,s.nodeProbe_cast]
      rfl
    rw [nodePricesQ,h]
    rfl
  simp only [tapePass,tapeDense_eq,hh]
  rfl

theorem tapePass_correct : PassCorrect s s.tapeLimits (s.tapePass realLE) := by
  rw [s.tapePass_eq]
  exact s.tapeData.correct
end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.tapePass_correct
