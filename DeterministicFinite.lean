import DetScheme
import DetTapeCode

/-! A deterministic, finite-query comparison algorithm with no unproved
mathematical hypotheses. This version enumerates independent threshold
tapes. Its charge is explicit but not polynomial. -/
namespace Tight.Final
open Tight.Exec Tight.Exec.DetOuter Tight.FiniteLP Tight.Certificate Tight.Greedy

variable {η ε : ℚ} {gs : List Mesh} (h : LowerValid η gs)
    {R : Type} [Field R]

def finiteRun (cmp : R → R → Bool) (n : ℕ) : Prog (Fin n) R (Greedy.Sub n) :=
  run cmp (compareAll cmp (fun j => (h.pass j).tapePass cmp n))
    (total (fun j => (h.pass j).tapeLimits)) η

def preparedDetFinite (he : 0 < ε) (cmp : R → R → Bool) (n : ℕ) :=
  finiteRun (Search.run_spec he).1 cmp n

def finiteBudget (he : 0 < ε) (w : Rate) (n : ℕ) :=
  let h := (Search.run_spec he).1
  cost (total fun j => (h.pass j).tapeLimits) (Search.run he).η w n

noncomputable def finiteImpl : Implementation where
  limits := Stage.tapeLimits
  code s := s.tapePass realLE
  correct s := s.tapePass_correct

lemma finite_pure (he : 0 < ε) (n : ℕ) :
    (preparedDetFinite he realLE n).Pure :=
  finiteImpl.pure (Search.run_spec he).1 n

theorem prepared_det_finite (he : 0 < ε) {n : ℕ} {M : Mat n}
    {E : Env (Fin n) ℝ} (hi : Instance M E)
    (O : Greedy.Sub n) (ho : M.ind O) (opt : ∀ U, M.ind U → E.value U ≤ E.value O) :
    let t := preparedDetFinite he realLE n
    t.Pure ∧ ∀ w, t.Safe E w (finiteBudget he w n)
      (fun I => M.ind I ∧ (C-(ε:ℝ))*E.value O ≤ E.value I) :=
  finiteImpl.prepared_safe he hi ho opt

noncomputable def deterministicSet (he : 0 < ε) {n : ℕ} (E : Env (Fin n) ℝ) :=
  (preparedDetFinite he realLE n).pureRun E (finite_pure he n)

theorem deterministicSet_spec (he : 0 < ε) {n : ℕ} {M : Mat n}
    {E : Env (Fin n) ℝ} (hi : Instance M E)
    (O : Greedy.Sub n) (ho : M.ind O) (opt : ∀ U, M.ind U → E.value U ≤ E.value O) :
    M.ind (deterministicSet he E) ∧
    (C-(ε:ℝ))*E.value O ≤ E.value (deterministicSet he E) :=
  ((prepared_det_finite he hi O ho opt).2 valueRate).pureRun (finite_pure he n)

/-- One uniform program for all sizes, chosen before the instance.
No polynomial growth condition is imposed on b. -/
theorem det_finite_attain (δ : ℝ) (hδ : 0 < δ) :
    ∃ (t : Policy) (b : Rate → ℕ → ℕ), (∀ n, (t n).Pure) ∧
      ∀ n (M : Mat n) (E : Env (Fin n) ℝ), Instance M E →
        ∀ O, M.ind O → (∀ U, M.ind U → E.value U ≤ E.value O) →
        ∀ w, (t n).Safe E w (b w n) (fun I => M.ind I ∧ (C-δ)*E.value O ≤ E.value I) := by
  obtain ⟨r,hr,hrδ⟩ := exists_rat_btwn hδ
  have hp : 0 < r := by exact_mod_cast hr
  refine ⟨preparedDetFinite hp realLE,finiteBudget hp,finite_pure hp,?_⟩
  intro n M E hi O ho opt w
  apply ((prepared_det_finite hp hi O ho opt).2 w).mono le_rfl
  rintro I ⟨hI,hv⟩
  exact ⟨hI,(mul_le_mul_of_nonneg_right (sub_le_sub_left hrδ.le C) (hi.nn O)).trans hv⟩

end Tight.Final
#print axioms Tight.Final.prepared_det_finite
#print axioms Tight.Final.deterministicSet_spec
#print axioms Tight.Final.det_finite_attain
