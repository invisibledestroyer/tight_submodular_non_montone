import ExecProgram
import PackProgress

namespace Tight.Packing
open Tight.Exec
variable {I R : Type} [DecidableEq I] (A B : Finset I) (i : I)

def options (j : I) := (insert j (A.erase i),insert i (B.erase j))

def seek : List I → Prog I R (Finset I × Finset I)
  | [] => .done (A,B)
  | j::l => .check (options A B i j).1 fun u =>
      .check (options A B i j).2 fun v =>
        if decide (j ∈ B ∧ j ∉ A) && u && v then .done (options A B i j)
        else seek l

def plan (l : List I) : Prog I R (Finset I × Finset I) :=
  match l.find? (fun e => decide (e ∈ A ∧ e ∉ B)) with
  | some e => .check (insert e B) fun r =>
    if r then .done (A.erase e,insert e B) else seek A B e l
  | none =>
    match l.find? (fun j => decide (j ∈ B ∧ j ∉ A)) with
    | some j => .done (insert j A,B.erase j)
    | none => .done (A,B)

variable (E : Env I R) (w : Rate) (l : List I)

lemma seek_safe : (seek A B i l).Safe E w (l.length * (w.test+w.test))
    (fun z => z = match l.find? (fun j => decide (j ∈ B ∧ j ∉ A) &&
      E.test (insert j (A.erase i)) && E.test (insert i (B.erase j))) with
    | some j => (insert j (A.erase i),insert i (B.erase j))
    | none => (A,B)) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [seek,List.length_cons,Nat.succ_mul,Prog.Safe,Prog.Safe]
    refine ⟨by omega,by omega,?_⟩
    rw [show l.length * (w.test+w.test) + (w.test+w.test) - w.test - w.test =
        l.length * (w.test+w.test) by omega]
    simp only [options,List.find?_cons]
    cases (decide (j ∈ B ∧ j ∉ A) && E.test (insert j (A.erase i)) &&
      E.test (insert i (B.erase j)))
    · exact ih
    rfl

def planCost (w : Rate) (n : ℕ) := w.test + n*(w.test+w.test)

lemma plan_safe : (plan A B l).Safe E w (planCost w l.length) (· = proposal E.test l A B) := by
  unfold plan proposal
  cases l.find? (fun e => decide (e ∈ A ∧ e ∉ B)) with
  | none =>
    cases l.find? (fun j => decide (j ∈ B ∧ j ∉ A)) <;> rfl
  | some e =>
    dsimp only
    rw [Prog.Safe,planCost,Nat.add_sub_cancel_left]
    refine ⟨Nat.le_add_right _ _,?_⟩
    split
    · rfl
    exact seek_safe A B e E w l

end Tight.Packing
#print axioms Tight.Packing.plan_safe
