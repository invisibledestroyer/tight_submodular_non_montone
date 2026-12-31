import ExecLoops

namespace Tight.Exec
open Finset Tight.Sampling Tight.MatroidRun
variable {I R : Type} [DecidableEq I]

def baseRead (cmp : R → R → Bool) : List I → Prog I R R
  | [] => .read ∅ fun x => .done x
  | i::l => .read {i} fun x => (baseRead cmp l).bind fun y =>
      .done (if cmp x y then y else x)

noncomputable def base (E : Env I ℝ) : List I → ℝ
  | [] => E.value ∅
  | i::l => max (E.value {i}) (base E l)

lemma base_safe {cmp : ℝ → ℝ → Bool} (hc : ∀ x y, cmp x y = true ↔ x ≤ y)
    (E : Env I ℝ) (w : Rate) (l : List I) :
    (baseRead cmp l).Safe E w ((l.length+1)*w.value) (· = base E l) := by
  induction l with
  | nil => simp [baseRead,Prog.Safe,base]
  | cons i l ih =>
    rw [baseRead,base,Prog.Safe,List.length_cons,Nat.succ_mul,Nat.add_sub_cancel]
    refine ⟨Nat.le_add_left _ _,?_⟩
    apply ih.bind (c := 0)
    rintro a rfl
    rw [Prog.Safe]
    split
    · rename_i h
      exact (max_eq_right ((hc _ _).mp h)).symm
    rename_i h
    exact (max_eq_left (le_of_not_ge (mt (hc _ _).mpr h))).symm

lemma base_iff (E : Env I ℝ) (l : List I) (b : ℝ) :
    base E l ≤ b ↔ E.value ∅ ≤ b ∧ ∀ i ∈ l, E.value {i} ≤ b := by
  induction l with
  | nil => simp [base]
  | cons i l ih =>
    simp only [base,max_le_iff,ih,List.forall_mem_cons]
    tauto

lemma base_full {n : ℕ} (E : Env (Fin n) ℝ) {l : List (Fin n)} (hl : Full l) :
    base E l = baseValue E.value := by
  refine le_antisymm ((base_iff E l _).mpr ⟨base_empty _,fun i _ => base_singleton _ i⟩) ?_
  have h := (base_iff E l _).mp le_rfl
  apply sup'_le
  intro U hu
  rcases mem_insert.mp hu with rfl|hu
  · exact h.1
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact h.2 i (hl.2 i)

end Tight.Exec
#print axioms Tight.Exec.base_safe
#print axioms Tight.Exec.base_full
