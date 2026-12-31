import DetRoundJoint
import ExecCandidate

namespace Tight.DetRound
open Exec
variable {I R α : Type}

lemma select_pure (le : R → R → Bool) {run : α → Prog I R (Finset I)}
    (h : ∀ x, (run x).Pure) (l : List α) : (Exec.select le run l).Pure := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [Exec.select]
    exact (h x).bind fun _ => ih.bind fun _ _ _ => True.intro

lemma select_ge {le : ℝ → ℝ → Bool} (hle : ∀ x y, le x y = true ↔ x ≤ y)
    {run : α → Prog I ℝ (Finset I)} {P : Finset I → Prop}
    {E : Env I ℝ} {w : Rate} {v : α → ℝ} {l : List α} {b : ℕ}
    (he : P ∅) (h : ∀ x ∈ l, (run x).Safe E w b (fun U => P U ∧ v x ≤ E.value U)) :
    (Exec.select le run l).Safe E w (l.length * (b+(w.value+w.value)))
      (fun U => P U ∧ ∀ x ∈ l, v x ≤ E.value U) := by
  induction l with
  | nil => exact ⟨he,by simp⟩
  | cons x l ih =>
    rw [Exec.select,List.length_cons,Nat.succ_mul,
      show l.length * (b+(w.value+w.value)) + (b+(w.value+w.value)) =
      b + (l.length * (b+(w.value+w.value)) + (w.value+w.value)) by omega]
    apply (h x (by simp)).bind
    intro U hu
    apply (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))).bind
    intro V hv
    rw [better,Prog.Safe,Prog.Safe,Nat.add_sub_cancel_left,Prog.Safe]
    refine ⟨Nat.le_add_right _ _,le_rfl,?_⟩
    split
    · rename_i hle'
      refine ⟨hv.1,fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hu.2.trans ((hle _ _).mp hle')
      exact hv.2 y hy
    rename_i hle'
    refine ⟨hu.1,fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hu.2
    exact (hv.2 y hy).trans (le_of_not_ge (mt (hle _ _).mpr hle'))

end Tight.DetRound

namespace Tight.FiniteLP.Stage
open Tight.DetRound Tight.Sampling Tight.LocalMoves Tight.Exec Tight.Packing Finset
variable {n : ℕ} {A R : Type} [Fintype A] [Encodable A] (s : Stage) (u : Point (Fin n))
    (d : DenseList s u A) (a : State (Fin n) (s.Color n))

def roundDiag [Field R] (rel : R → R → Bool) (X : s.g.Diag) : Prog (Fin n) R (Finset (Fin n)) :=
  s.detRoundProg u a.W (s.jointMass u d X) (s.jointSet u d a X) (List.finRange n) rel

def bestDiag [Field R] (rel : R → R → Bool) : Prog (Fin n) R (Finset (Fin n)) :=
  Exec.select rel (s.roundDiag u d a rel) s.g.diags

theorem bestDiag_pure [Field R] (rel : R → R → Bool) : (s.bestDiag u d a rel).Pure :=
  select_pure rel (run := s.roundDiag u d a rel) (fun _ => s.detRound_pure _ _ _ _ _ _) _

def bestDiagCost (n D k : ℕ) (w : Rate) :=
  s.g.diags.length * (s.detRoundCost n (D * Fintype.card (Finset (s.Color n))) k w +
    (w.value+w.value))

variable (c : Coupled s u A) (E : Env (Fin n) ℝ) (w : Rate)
    {P : Finset (Fin n) → Prop} {rel : ℝ → ℝ → Bool}

def diagCap (rel : ℝ → ℝ → Bool) (k : ℕ) (X : s.g.Diag) :=
  s.detRoundCap u a.W (s.jointMass u d X) (s.jointSet u d a X) (List.finRange n) E.test
    (DetRound.compare rel (s.jointMass u d X) (s.jointSet u d a X) (List.finRange n) E.value) k

theorem bestDiag_safe (M : Independent P) (ht : ∀ Y, E.test Y = true ↔ P Y)
    (hw : s.res u P a.W) (hle : ∀ x y, rel x y = true ↔ x ≤ y)
    (hf : Compare.Submodular E.value)
    (ha : ∀ X, s.g.candidate X → s.DenseAssociated u X c)
    {k : ℕ} (hk : ∀ X, s.g.candidate X → s.diagCap u (s.listDet u c) a E rel k X) :
    (s.bestDiag u (s.listDet u c) a rel).Safe E w (s.bestDiagCost n (Fintype.card A) k w)
      (fun U => P U ∧ ∀ X, s.g.candidate X →
        s.along u (s.listDet u c) E.value a X (Mesh.coordQ X.val none) ≤ E.value U) := by
  rw [bestDiag,bestDiagCost]
  simp_rw [← Mesh.in_diags]
  apply select_ge hle M.empty
  intro X hx
  have hX := (Mesh.in_diags X).mp hx
  have hl : Full (List.finRange n) := ⟨List.nodup_finRange _,fun i => List.mem_finRange i⟩
  have h := s.detRound_safe u E w M ht hw hle hl hf (s.joint_nn u (s.listDet u c) X)
    (s.joint_total u (s.listDet u c) X) (s.coupled_assoc u a X c (ha X hX))
    (s.joint_marginal u a X c hw.1 hX) (hk X hX)
  rw [Fintype.card_fin,show Fintype.card (s.Joint n A) =
    Fintype.card A * Fintype.card (Finset (s.Color n)) from Fintype.card_prod _ _] at h
  simp_rw [s.joint_value u a X c] at h
  exact h

theorem bestDiag_safe_all (M : Independent P) (ht : ∀ Y, E.test Y = true ↔ P Y)
    (hw : s.res u P a.W) (hle : ∀ x y, rel x y = true ↔ x ≤ y)
    (hf : Compare.Submodular E.value)
    (ha : ∀ X, s.g.candidate X → s.DenseAssociated u X c) :
    (s.bestDiag u (s.listDet u c) a rel).Safe E w (s.bestDiagCost n (Fintype.card A) n w)
      (fun U => P U ∧ ∀ X, s.g.candidate X →
        s.along u (s.listDet u c) E.value a X (Mesh.coordQ X.val none) ≤ E.value U) := by
  apply s.bestDiag_safe u a c E w M ht hw hle hf ha
  intro X _
  unfold diagCap detRoundCap
  simpa only [Fintype.card_fin] using cap_all E.test
    (DetRound.compare rel (s.jointMass u (s.listDet u c) X) (s.jointSet u (s.listDet u c) a X)
      (List.finRange n) E.value) (List.finRange n)
    (refineMix (margQ (s.jointMass u (s.listDet u c) X) (s.jointSet u (s.listDet u c) a X))
      (List.finRange n) (s.packedMixture u E.test a.W))

theorem major_bestDiagCost {D k : ℕ → ℕ} (hD : Major D) (b : ℕ)
    (hk : ∀ n, k n ≤ 2 + 2 * (Nat.log 2 (2*n) + b)) :
    Major (fun n => s.bestDiagCost n (D n) (k n) w) :=
  (Major.const s.g.diags.length).mul ((s.major_detRoundCost w
    (hD.mul s.major_searchColors.2) b hk).add (Major.const (w.value+w.value)))

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.bestDiag_pure
#print axioms Tight.FiniteLP.Stage.bestDiag_safe
#print axioms Tight.FiniteLP.Stage.bestDiag_safe_all
#print axioms Tight.FiniteLP.Stage.major_bestDiagCost
