import ExecMean

namespace Tight.Exec
variable {I R α : Type} (le : R → R → Bool) (run : α → Prog I R (Finset I))

def better (A B : Finset I) : Prog I R (Finset I) :=
  .read A fun a => .read B fun b => .done (if le a b then B else A)

/-- Evaluate each candidate once. The old candidate can be queried again. -/
def select : List α → Prog I R (Finset I)
  | [] => .done ∅
  | i::l => (run i).bind fun A => (select l).bind fun B => better le A B

variable {E : Env I R} {w : Rate} {P : Finset I → Prop} {b : ℕ} {l : List α}

lemma better_safe (w : Rate) (E : Env I R) {A B : Finset I} (ha : P A) (hb : P B) :
    (better le A B).Safe E w (w.value+w.value) P := by
  rw [better,Prog.Safe,Prog.Safe,Nat.add_sub_cancel_left,Prog.Safe]
  exact ⟨Nat.le_add_right _ _,le_rfl,by split <;> assumption⟩

lemma select_safe (he : P ∅) (h : ∀ i ∈ l, (run i).Safe E w b P) :
    (select le run l).Safe E w (l.length * (b+(w.value+w.value))) P := by
  induction l with
  | nil => exact he
  | cons i l ih =>
    rw [select,List.length_cons,Nat.succ_mul,
      show l.length * (b+(w.value+w.value)) + (b+(w.value+w.value)) =
      b + (l.length * (b+(w.value+w.value)) + (w.value+w.value)) by omega]
    apply (h i (by simp)).bind
    intro A ha
    apply (ih (fun j hj => h j (List.mem_cons_of_mem _ hj))).bind
    intro B hb
    exact better_safe le w E ha hb

variable {f : Finset I → ℝ}
  (hc : ∀ A B, le (E.value A) (E.value B) = true ↔ f A ≤ f B)
include hc

lemma better_mean (A B : Finset I) :
    (better le A B).mean E f = max (f A) (f B) := by
  rw [better,Prog.mean,Prog.mean,Prog.mean]
  split
  · rename_i h
    exact (max_eq_right ((hc _ _).mp h)).symm
  rename_i h
  exact (max_eq_left (le_of_not_ge (mt (hc _ _).mpr h))).symm

lemma select_mean (he : P ∅) (h : ∀ i ∈ l, (run i).Safe E w b P)
    {j : α} (hj : j ∈ l) :
    (run j).mean E f ≤ (select le run l).mean E f := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    have hi := h i (by simp)
    have hl := fun x hx => h x (List.mem_cons_of_mem i (show x ∈ l from hx))
    have hs := select_safe le run he hl
    rw [select,Prog.mean_bind]
    rcases List.mem_cons.mp hj with rfl | hj
    · apply hi.mean_mono
      intro A _
      rw [Prog.mean_bind]
      exact (Prog.mean_const (select le run l) E (f A)).symm.le.trans
        (hs.mean_mono (fun B _ => by rw [better_mean le hc]; exact le_max_left _ _))
    refine (ih hl hj).trans ?_
    refine (Prog.mean_const (run i) E _).symm.le.trans ?_
    apply hi.mean_mono
    intro A _
    rw [Prog.mean_bind]
    exact hs.mean_mono (fun B _ => by rw [better_mean le hc]; exact le_max_right _ _)

end Tight.Exec
#print axioms Tight.Exec.select_safe
#print axioms Tight.Exec.select_mean
