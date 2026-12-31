import ExecSum
import LocalMoves

namespace Tight.Exec.Prog
open Finset
variable {I R J α β : Type}

/-- There is no coin node on any branch, even with arbitrary oracle replies. -/
def Pure : Prog I R α → Prop
  | .done _ => True
  | .check _ k => ∀ b, Pure (k b)
  | .read _ k => ∀ r, Pure (k r)
  | .toss _ _ => False

lemma Pure.bind {p : Prog I R α} {k : α → Prog I R β} (h : p.Pure)
    (hk : ∀ x, (k x).Pure) : (p.bind k).Pure := by
  induction p with
  | done x => exact hk x
  | check U q ih => exact fun b => ih b (h b)
  | read U q ih => exact fun b => ih b (h b)
  | toss => contradiction

lemma Pure.sumAll [Zero R] [Add R] [Fintype J] [Encodable J]
    {q : J → Prog I R R} (h : ∀ j, (q j).Pure) : (sumAll q).Pure := by
  suffices ∀ l, (accumulate q l).Pure from this _
  intro l
  induction l with
  | nil => exact True.intro
  | cons a l ih =>
    rw [accumulate,plus]
    exact (h _).bind fun _ => ih.bind fun _ => True.intro

variable {E : Env I R} {w : Rate} {b : ℕ}

lemma safe_exact_sum [AddCommMonoid R] [Fintype J] [Encodable J]
    {q : J → Prog I R R} {f : J → R}
    (h : ∀ j, (q j).Safe E w b (· = f j)) :
    (sumAll q).Safe E w (Fintype.card J*b) (· = ∑ j, f j) := by
  classical
  have ha (l : List J) (hl : l.Nodup) :
      (accumulate q l).Safe E w (l.length*b) (· = ∑ j ∈ l.toFinset, f j) := by
    induction l with
    | nil => simp [accumulate,Safe]
    | cons j l ih =>
      rw [accumulate,plus,List.length_cons,Nat.succ_mul,Nat.add_comm,List.toFinset_cons,
        sum_insert (by simpa using (List.nodup_cons.mp hl).1)]
      apply (h j).bind
      rintro _ rfl
      exact (ih (List.nodup_cons.mp hl).2).bind (c := 0) (by rintro _ rfl; rfl)
  simpa [sumAll] using ha _ (Encodable.sortedUniv_nodup J)

def first (test : J → Prog I R Bool) : List J → Prog I R (Option J)
  | [] => .done none
  | j::l => (test j).bind fun ok => if ok then .done (some j) else first test l

lemma Pure.first {test : J → Prog I R Bool} (h : ∀ j, (test j).Pure) (l : List J) :
    (first test l).Pure := by
  induction l with
  | nil => exact True.intro
  | cons j l ih =>
    rw [Prog.first]
    exact (h j).bind fun ok => by cases ok; exact ih; exact True.intro

lemma safe_first {test : J → Prog I R Bool} {val : J → Bool}
    (h : ∀ j, (test j).Safe E w b (· = val j)) (l : List J) :
    (first test l).Safe E w (l.length*b) (· = l.find? val) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [first,List.length_cons,Nat.succ_mul,Nat.add_comm,List.find?_cons]
    apply (h j).bind
    rintro _ rfl
    cases val j
    · exact ih
    rfl

end Tight.Exec.Prog

namespace Tight.LocalMoves
open Tight.Exec Finset

/-- Rational data with one entry per dense/color outcome and diagonal
point. The weight includes the potential multiplier for that point. -/
structure Table (I C Ω : Type) where
  μ : Ω → ℚ
  r : Ω → ℚ
  dense : Ω → Finset I
  colors : Ω → Finset C

namespace Table
variable {I C Ω R : Type} [DecidableEq I] [DecidableEq C] [Fintype Ω] [Encodable Ω]
    (p : Table I C Ω) (s : State I C)

def query (o : Ω) := p.dense o ∪ s.W.filter (fun i => s.c i ∈ p.colors o)

def evaluate [Field R] : Prog I R R :=
  Prog.sumAll fun o => .read (p.query s o) (fun a => .done (p.μ o • a))

theorem evaluate_pure [Field R] : (p.evaluate s : Prog I R R).Pure :=
  Prog.Pure.sumAll fun _ _ => True.intro

theorem evaluate_exact [Field R] (E : Env I R) (w : Rate) :
    (p.evaluate s).Safe E w (Fintype.card Ω*w.value)
      (· = ∑ o, p.μ o • E.value (p.query s o)) := by
  apply Prog.safe_exact_sum
  intro o
  rw [Prog.Safe,Prog.Safe]
  exact ⟨le_refl _,rfl⟩

end Table
end Tight.LocalMoves
#print axioms Tight.Exec.Prog.safe_exact_sum
#print axioms Tight.Exec.Prog.safe_first
#print axioms Tight.LocalMoves.Table.evaluate_exact
