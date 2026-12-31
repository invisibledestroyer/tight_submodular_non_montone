import DetNormal
import DetRoundCandidate
import DenseArmBound
import DenseArmProg
import DetPriceProg

/-! The actual deterministic oracle pass. The interface only abstracts the
finite sample space and the method used to round its feasible diagonals.
The instance allDiags below runs a concrete exchange program. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Tight.Greedy Tight.Exec Tight.LocalMoves Tight.Exec.DetOuter
variable {s : Stage} {A : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Encodable (A n)]

structure Data (s : Stage) (A : ℕ → Type) [∀ n, Fintype (A n)] where
  law : ∀ n (u : Point (Fin n)), Coupled s u (A n)
  round : ∀ n, Point (Fin n) → State (Fin n) (s.Color n) → Prog (Fin n) ℝ (Greedy.Sub n)
  cost : Rate → ℕ → ℕ
  pure : ∀ n u a, (round n u a).Pure
  safe : ∀ n (u : Point (Fin n)) (a : State (Fin n) (s.Color n))
    (M : Mat n) (E : Env (Fin n) ℝ) (w : Rate), Instance M E → s.res u M.ind a.W →
    (round n u a).Safe E w (cost w n)
      (fun I => M.ind I ∧ s.Covers u (law n u) a E.value (E.value I))

def allDiags (c : ∀ n (u : Point (Fin n)), s.Coupled u (A n))
    (ha : ∀ n u X, s.g.candidate X → s.DenseAssociated u X (c n u)) : Data s A where
  law := c
  round n u a := s.bestDiag u (s.listDet u (c n u)) a realLE
  cost w n := s.bestDiagCost n (Fintype.card (A n)) n w
  pure _ u a := s.bestDiag_pure u _ a _
  safe n u a M E w hi hw := s.bestDiag_safe_all u a (c n u) E w (Packing.ofMat M)
    hi.tested hw realLE_iff hi.sub (ha n u)

namespace Data
variable (p : Data s A)

def limits : Limits where
  scale := s.D
  charge w n :=
    s.tableCost w n (Fintype.card (A n)) +
      (s.nodePricesCost n (Fintype.card (A n)) w +
        (s.dirCost w n (Fintype.card (A n)) + p.cost w n))

def code : Code ℝ := fun n u B =>
  let c := p.law n u
  let d := s.listDet u c
  (s.selectSparse u d realLE B).bind fun a =>
  (s.nodePricesProg u c a).bind fun g =>
  (s.queryDir u d a g).bind fun r =>
  (p.round n u a).bind fun I =>
    .done (I,r)

theorem code_pure (n : ℕ) (u : Point (Fin n)) (B : ℝ) :
    (p.code n u B).Pure := by
  unfold code
  dsimp only
  apply (s.selectSparse_pure _ _ _ _).bind
  intro a
  apply (s.nodePrices_pure u (p.law n u) a).bind
  intro g
  apply (s.queryDir_pure _ _ _ g).bind
  intro r
  exact (p.pure n u a).bind fun _ => True.intro

theorem correct : PassCorrect s p.limits p.code := by
  refine ⟨p.code_pure,?_⟩
  intro n M E O B hi hO ho hn hb _ hB hu w u hx
  let c := p.law n u
  let d := s.listDet u c
  apply (s.selectSparse_safe u d hi ho hb hu hx realLE_iff hn hB w).bind
  intro a hs
  apply (s.nodePrices_safe u c a E w).bind
  rintro _ rfl
  apply (s.queryDir_safe u d a (s.gDet u c a E.value) E w).bind
  rintro _ rfl
  apply (p.safe n u a M E w hi hs.1).bind (c := 0)
  rintro I ⟨hI,hr⟩
  exact s.passResult_of_fixed u d a hi ho hb hu (s.gDet u c a E.value)
    (s.assignment u c a E.value (E.value I)) hO hs
    (s.det_fixed u c a E.value hi.tested hs.1 hi.sub hi.nn ho hr)
    (s.nodePrice_abs u c a hi.nn hu) hI le_rfl

omit [∀ n, Encodable (A n)] in
lemma major (ha : Major (fun n => Fintype.card (A n))) (hc : ∀ w, Major (p.cost w))
    (w : Rate) : Major (p.limits.charge w) :=
  (s.major_tableCost w ha).add ((s.major_nodePricesCost w ha).add
    ((s.major_dirCost w ha).add (hc w)))

theorem spec (ha : Major (fun n => Fintype.card (A n))) (hc : ∀ w, Major (p.cost w)) :
    PassSpec s p.limits p.code :=
  ⟨p.correct,p.major ha hc⟩

end Data
end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.allDiags
#print axioms Tight.FiniteLP.Stage.Data.correct
#print axioms Tight.FiniteLP.Stage.Data.spec
