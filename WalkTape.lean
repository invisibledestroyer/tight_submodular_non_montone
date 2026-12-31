import WalkCandidate
import DetTapeCode

/-! A complete unconditional instance of the tight-set rounding algorithm
with independent rational threshold tapes. Their support remains exponential.
The finite oracle program uses only rational coefficients and a supplied
comparison operator. -/
namespace Tight.FiniteLP.Stage
open Tight.Exec Tight.Exec.DetOuter Tight.LocalMoves Tight.ThresholdLaw
variable (s : Stage) {R : Type}

def tapeWalkPass [Field R] (rel : R → R → Bool) (n : ℕ) : CompareCode R n := fun u B =>
  (s.selectSparse u (s.tapeDense u) rel B).bind fun a =>
  (s.nodePricesQ u a (fun x o => pickQ x (o : s.Tapes n)) ThresholdLaw.weight).bind fun g =>
  (s.queryDir u (s.tapeDense u) a g).bind fun r =>
  (s.walkBest u (s.tapeDense u) a rel).bind fun I =>
    .done (I,r)

def tapeWalkLimits : Limits where
  scale := s.D
  charge w n :=
    let t := Fintype.card (s.Tapes n)
    s.tableCost w n t + (s.nodePricesCost n t w +
      (s.dirCost w n t + s.walkBestCost n t w))

noncomputable def tapeWalkData : Data s s.Tapes :=
  walkData (fun _ u => s.independentCoupled u) (fun _ u X _ => s.independent_assoc u X)

lemma tapeWalkPass_eq : s.tapeWalkPass realLE = s.tapeWalkData.code := by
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
  simp only [tapeWalkPass,tapeDense_eq,hh]
  rfl

theorem tapeWalkPass_correct : PassCorrect s s.tapeWalkLimits (s.tapeWalkPass realLE) := by
  rw [s.tapeWalkPass_eq]
  exact s.tapeWalkData.correct

end Tight.FiniteLP.Stage

namespace Tight.Final
open Tight.Exec Tight.Exec.DetOuter Tight.FiniteLP Tight.Certificate Tight.Greedy
variable {η ε : ℚ} {gs : List Mesh} (h : LowerValid η gs)
    {R : Type} [Field R]

def walkRun (cmp : R → R → Bool) (n : ℕ) : Prog (Fin n) R (Greedy.Sub n) :=
  run cmp (compareAll cmp (fun j => (h.pass j).tapeWalkPass cmp n))
    (total (fun j => (h.pass j).tapeWalkLimits)) η

def preparedWalk (he : 0 < ε) (cmp : R → R → Bool) (n : ℕ) :=
  walkRun (Search.run_spec he).1 cmp n

def walkBudget (he : 0 < ε) (w : Rate) (n : ℕ) :=
  let h := (Search.run_spec he).1
  cost (total fun j => (h.pass j).tapeWalkLimits) (Search.run he).η w n

noncomputable def walkImpl : Implementation where
  limits := Stage.tapeWalkLimits
  code s := s.tapeWalkPass realLE
  correct s := s.tapeWalkPass_correct

lemma walk_pure (he : 0 < ε) (n : ℕ) :
    (preparedWalk he realLE n).Pure :=
  walkImpl.pure (Search.run_spec he).1 n

theorem prepared_walk (he : 0 < ε) {n : ℕ} {M : Mat n}
    {E : Env (Fin n) ℝ} (hi : Instance M E)
    (O : Greedy.Sub n) (ho : M.ind O) (opt : ∀ U, M.ind U → E.value U ≤ E.value O) :
    let t := preparedWalk he realLE n
    t.Pure ∧ ∀ w, t.Safe E w (walkBudget he w n)
      (fun I => M.ind I ∧ (C-(ε:ℝ))*E.value O ≤ E.value I) :=
  walkImpl.prepared_safe he hi ho opt

noncomputable def walkSet (he : 0 < ε) {n : ℕ} (E : Env (Fin n) ℝ) :=
  (preparedWalk he realLE n).pureRun E (walk_pure he n)

theorem walkSet_spec (he : 0 < ε) {n : ℕ} {M : Mat n}
    {E : Env (Fin n) ℝ} (hi : Instance M E)
    (O : Greedy.Sub n) (ho : M.ind O) (opt : ∀ U, M.ind U → E.value U ≤ E.value O) :
    M.ind (walkSet he E) ∧ (C-(ε:ℝ))*E.value O ≤ E.value (walkSet he E) :=
  ((prepared_walk he hi O ho opt).2 valueRate).pureRun (walk_pure he n)

theorem walk_attain (δ : ℝ) (hδ : 0 < δ) :
    ∃ (t : Policy) (b : Rate → ℕ → ℕ), (∀ n, (t n).Pure) ∧
      ∀ n (M : Mat n) (E : Env (Fin n) ℝ), Instance M E →
        ∀ O, M.ind O → (∀ U, M.ind U → E.value U ≤ E.value O) →
        ∀ w, (t n).Safe E w (b w n) (fun I => M.ind I ∧ (C-δ)*E.value O ≤ E.value I) := by
  obtain ⟨r,hr,hrδ⟩ := exists_rat_btwn hδ
  have hp : 0 < r := by exact_mod_cast hr
  refine ⟨preparedWalk hp realLE,walkBudget hp,walk_pure hp,?_⟩
  intro n M E hi O ho opt w
  apply ((prepared_walk hp hi O ho opt).2 w).mono le_rfl
  rintro I ⟨hI,hv⟩
  exact ⟨hI,(mul_le_mul_of_nonneg_right (sub_le_sub_left hrδ.le C) (hi.nn O)).trans hv⟩

end Tight.Final
#print axioms Tight.FiniteLP.Stage.tapeWalkPass_correct
#print axioms Tight.Final.prepared_walk
#print axioms Tight.Final.walkSet_spec
#print axioms Tight.Final.walk_attain
