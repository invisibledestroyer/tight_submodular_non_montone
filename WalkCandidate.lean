import WalkRound
import WalkPackStage
import DetScheme

/-! Rounding every feasible grid diagonal with the tight-set walk, then
selecting the best result. The denominator and the number of diagonals
are fixed by the stage. -/
namespace Tight.FiniteLP.Stage
open Tight.DetRound Tight.Sampling Tight.LocalMoves Tight.Exec Tight.Exec.DetOuter
open Tight.Packing Finset
section Selection
variable {n : ℕ} {A R : Type} [Fintype A] [Encodable A] (s : Stage) (u : Point (Fin n))
    (d : DenseList s u A) (a : State (Fin n) (s.Color n))

def walkDiag [Field R] (rel : R → R → Bool) (X : s.g.Diag) : Prog (Fin n) R (Finset (Fin n)) :=
  GridRound.round rel (s.jointMass u d X) (s.jointSet u d a X) (List.finRange n) s.gridDen

def walkBest [Field R] (rel : R → R → Bool) : Prog (Fin n) R (Finset (Fin n)) :=
  Exec.select rel (s.walkDiag u d a rel) s.g.diags

theorem walkBest_pure [Field R] (rel : R → R → Bool) : (s.walkBest u d a rel).Pure :=
  select_pure rel (run := s.walkDiag u d a rel)
    (fun _ => GridRound.round_pure _ _ _ _ _) _

def walkBestCost (n D : ℕ) (w : Rate) :=
  s.g.diags.length * (GridRound.cost s.gridDen n (D * Fintype.card (Finset (s.Color n))) w +
    (w.value+w.value))

variable (c : Coupled s u A) (E : Env (Fin n) ℝ) (w : Rate)
    {P : Finset (Fin n) → Prop} {rel : ℝ → ℝ → Bool}

theorem walkBest_safe (M : Independent P) (ht : ∀ Y, E.test Y = true ↔ P Y)
    (hw : s.res u P a.W) (hle : ∀ x y, rel x y = true ↔ x ≤ y)
    (hf : Compare.Submodular E.value)
    (ha : ∀ X, s.g.candidate X → s.DenseAssociated u X c) :
    (s.walkBest u (s.listDet u c) a rel).Safe E w (s.walkBestCost n (Fintype.card A) w)
      (fun U => P U ∧ s.Covers u c a E.value (E.value U)) := by
  simp only [walkBest,walkBestCost,Covers,← Mesh.in_diags]
  apply select_ge hle M.empty
  intro X hx
  have hX := (Mesh.in_diags X).mp hx
  have hl : Full (List.finRange n) := ⟨List.nodup_finRange _,fun i => List.mem_finRange i⟩
  obtain ⟨hz,hfull,he⟩ := s.grid_start u a X c M ht hw hX
  have h := GridRound.round_safe E w M ht hle hl hf (s.joint_nn u (s.listDet u c) X)
    (s.joint_total u (s.listDet u c) X) (s.coupled_assoc u a X c (ha X hX))
    s.gridDen_pos hz hfull he
  rw [Fintype.card_fin,show Fintype.card (s.Joint n A) =
    Fintype.card A * Fintype.card (Finset (s.Color n)) from Fintype.card_prod _ _] at h
  simp_rw [s.joint_value u a X c] at h
  exact h

theorem major_walkBestCost {D : ℕ → ℕ} (hD : Major D) :
    Major (fun n => s.walkBestCost n (D n) w) :=
  (Major.const s.g.diags.length).mul ((GridRound.major_cost s.gridDen w
    (hD.mul s.major_searchColors.2)).add (Major.const (w.value+w.value)))

end Selection

section Family
variable {s : Stage} {B : ℕ → Type} [∀ n, Fintype (B n)] [∀ n, Encodable (B n)]
    (c : ∀ n (u : Point (Fin n)), s.Coupled u (B n))
    (ha : ∀ n u X, s.g.candidate X → s.DenseAssociated u X (c n u))

noncomputable def walkData : Data s B where
  law := c
  round n u a := s.walkBest u (s.listDet u (c n u)) a realLE
  cost w n := s.walkBestCost n (Fintype.card (B n)) w
  pure _ u a := s.walkBest_pure u _ a _
  safe n u a M E w hi hw := s.walkBest_safe u a (c n u) E w (Packing.ofMat M)
    hi.tested hw realLE_iff hi.sub (ha n u)

theorem major_walkData (hB : Major (fun n => Fintype.card (B n))) (w : Rate) :
    Major ((walkData c ha).cost w) :=
  s.major_walkBestCost w hB

theorem walkData_spec (hB : Major (fun n => Fintype.card (B n))) :
    PassSpec s (walkData c ha).limits (walkData c ha).code :=
  (walkData c ha).spec hB (major_walkData c ha hB)

end Family
end Tight.FiniteLP.Stage

namespace Tight.Exec.DetOuter
open Tight.FiniteLP

/-- Only the finite dense coupling remains to be supplied. Its support
size must be bounded uniformly over points of each ground size. -/
def DenseSupply : Prop :=
  ∀ s : Stage, ∃ (A : ℕ → Type) (i : ∀ n, Fintype (A n)) (_ : ∀ n, Encodable (A n)),
    letI := i
    ∃ c : ∀ n (u : Point (Fin n)), s.Coupled u (A n),
      Major (fun n => Fintype.card (A n)) ∧
      ∀ n u X, s.g.candidate X → s.DenseAssociated u X (c n u)

theorem efficient_of_supply (h : DenseSupply) : EfficientData := by
  intro s
  obtain ⟨A,i,e,c,hm,ha⟩ := h s
  exact ⟨A,i,e,Stage.walkData c ha,hm,Stage.major_walkData c ha hm⟩

theorem common_of_supply (h : DenseSupply) :
    IsLUB (Match.ratios family) Certificate.C ∧ IsLUB Hardness.poly Certificate.C :=
  common_of_data (efficient_of_supply h)

end Tight.Exec.DetOuter

#print axioms Tight.FiniteLP.Stage.walkBest_safe
#print axioms Tight.FiniteLP.Stage.major_walkData
#print axioms Tight.FiniteLP.Stage.walkData_spec
#print axioms Tight.Exec.DetOuter.efficient_of_supply
#print axioms Tight.Exec.DetOuter.common_of_supply
