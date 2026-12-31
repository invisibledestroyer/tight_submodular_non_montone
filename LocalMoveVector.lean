import LocalMoveRun
import StageLaw

namespace Tight.Exec.Prog
open Finset

variable {I R J : Type} [DecidableEq I]

def diffAll [Fintype J] [Encodable J] [Field R]
    (μ : J → ℚ) (A B : J → Finset I) : Prog I R R :=
  sumAll fun j => .read (A j) fun a => .read (B j) fun b => .done (μ j • (a-b))

omit [DecidableEq I] in
theorem diffAll_pure [Fintype J] [Encodable J] [Field R]
    (μ : J → ℚ) (A B : J → Finset I) : (diffAll μ A B : Prog I R R).Pure :=
  Pure.sumAll fun _ _ _ => True.intro

omit [DecidableEq I] in
theorem diffAll_safe [Fintype J] [Encodable J] (E : Env I ℝ) (w : Rate)
    (μ : J → ℚ) (A B : J → Finset I) :
    (diffAll μ A B).Safe E w (Fintype.card J*(w.value+w.value))
      (· = ∑ j, (μ j:ℝ) * (E.value (A j)-E.value (B j))) := by
  apply safe_exact_sum
  intro j
  rw [Safe,Safe,Safe,Nat.add_sub_cancel]
  exact ⟨Nat.le_add_right _ _,le_rfl,Rat.smul_def _ _⟩

theorem Pure.gather [Zero R] {f : I → Prog I R R} (h : ∀ i, (f i).Pure) (l : List I) :
    (gather f l).Pure := by
  induction l with
  | nil => exact True.intro
  | cons i l ih =>
    rw [Prog.gather]
    exact (h i).bind fun _ => ih.bind fun _ => True.intro

theorem gather_exact [Zero R] {E : Env I R} {w : Rate} {b : ℕ}
    {f : I → Prog I R R} {g : I → R} (h : ∀ i, (f i).Safe E w b (· = g i))
    {l : List I} (hl : ∀ i, i ∈ l) :
    (gather f l).Safe E w (l.length*b) (· = g) := by
  have aux (xs : List I) : (gather f xs).Safe E w (xs.length*b)
      (fun v => ∀ i ∈ xs, v i = g i) := by
    induction xs with
    | nil => simp [gather,Safe]
    | cons i xs ih =>
      rw [gather,List.length_cons,Nat.succ_mul,Nat.add_comm]
      apply (h i).bind
      rintro _ rfl
      apply ih.bind (c := 0)
      intro v hv
      rw [Safe]
      intro j hj
      by_cases he : j = i
      · rw [he,Function.update_self]
      rw [Function.update_of_ne he]
      exact hv j ((List.mem_cons.mp hj).resolve_left he)
  exact (aux l).mono le_rfl fun v hv => funext fun i => hv i (hl i)

end Tight.Exec.Prog

namespace Tight.FiniteLP.Stage
open Tight.Exec

variable (s : Stage)

def outcomeCount (n t : ℕ) :=
  Fintype.card s.g.Diag * (t * Fintype.card (Finset (s.Color n)))

theorem outcome_count (n : ℕ) (A : Type) [Fintype A] :
    Fintype.card (s.Outcomes n A) = s.outcomeCount n (Fintype.card A) := by
  simp [Outcomes,outcomeCount]

theorem major_outcomes {t : ℕ → ℕ} (ht : Major t) :
    Major (fun n => s.outcomeCount n (t n)) :=
  (Major.const _).mul (ht.mul s.major_searchColors.2)

def tableCost (w : Rate) (n t : ℕ) :=
  s.searchCost w n (s.searchColors n) (s.outcomeCount n t)

theorem major_tableCost (w : Rate) {t : ℕ → ℕ} (ht : Major t) :
    Major (fun n => s.tableCost w n (t n)) :=
  s.major_searchCost w s.major_searchColors.1 (s.major_outcomes ht)

lemma tableCost_eq (w : Rate) (n : ℕ) (A : Type) [Fintype A] :
    s.searchCost w n (Fintype.card (s.Color n)) (Fintype.card (s.Outcomes n A)) =
      s.tableCost w n (Fintype.card A) := by
  rw [s.outcome_count,tableCost,Fintype.card_fin]

end Tight.FiniteLP.Stage
#print axioms Tight.Exec.Prog.gather_exact
#print axioms Tight.Exec.Prog.diffAll_safe
#print axioms Tight.FiniteLP.Stage.major_tableCost
