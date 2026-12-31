import DetOuterFamily

namespace Tight.Exec.DetOuter
open Finset Tight.Greedy Tight.FiniteLP
variable {n m : ℕ} {R : Type}

/-- Run a pass once, retain its direction, and compare its candidate with
the best candidate from the remaining passes. -/
def collect [Zero R] (cmp : R → R → Bool) (p : Fin m → Prog (Fin n) R (Reply R n)) :
    List (Fin m) → Prog (Fin n) R (Greedy.Sub n × (Fin m → Reply R n))
  | [] => .done (∅,fun _ => (∅,fun _ => 0))
  | j :: l =>
    (p j).bind fun x =>
    (collect cmp p l).bind fun y =>
    (better cmp x.1 y.1).bind fun U =>
    .done (U,Function.update y.2 j x)

def compareAll [Field R] (cmp : R → R → Bool) (p : Fin m → CompareCode R n) :
    CompareCode R n := fun u B =>
  (collect cmp (fun j => p j u B) (List.finRange m)).bind fun x =>
    .done (x.1,fun i => (∑ j, (x.2 j).2 i) / m)

theorem collect_pure [Zero R] (cmp : R → R → Bool) {p : Fin m → Prog (Fin n) R (Reply R n)}
    (h : ∀ j, (p j).Pure) (l : List (Fin m)) : (collect cmp p l).Pure := by
  induction l with
  | nil => exact True.intro
  | cons j l ih =>
    rw [collect]
    apply (h j).bind
    intro x
    apply ih.bind
    intro y
    have ht : (better cmp x.1 y.1).Pure := fun _ _ => True.intro
    exact ht.bind fun _ => True.intro

theorem compareAll_pure [Field R] (cmp : R → R → Bool) {p : Fin m → CompareCode R n}
    (h : ∀ j u x, (p j u x).Pure) (u : Point (Fin n)) (B : R) :
    (compareAll cmp p u B).Pure :=
  (collect_pure cmp (fun j => h j u B) _).bind fun _ => True.intro

variable {E : Env (Fin n) ℝ} {w : Rate} {M : Mat n}

theorem collect_safe {cmp : ℝ → ℝ → Bool} (hc : ∀ x y, cmp x y = true ↔ x ≤ y)
    {p : Fin m → Prog (Fin n) ℝ (Reply ℝ n)} {b : ℕ}
    {Q : Fin m → Reply ℝ n → Prop}
    (h : ∀ j, (p j).Safe E w b (Q j)) (hf : ∀ j x, Q j x → M.ind x.1)
    (l : List (Fin m)) :
    (collect cmp p l).Safe E w (l.length*(b+(w.value+w.value)))
      (fun r => M.ind r.1 ∧ ∀ j ∈ l,
        Q j (r.2 j) ∧ E.value (r.2 j).1 ≤ E.value r.1) := by
  induction l with
  | nil => exact ⟨M.empty,by simp⟩
  | cons j l ih =>
    rw [collect,List.length_cons,Nat.succ_mul,
      show l.length*(b+(w.value+w.value))+(b+(w.value+w.value)) =
        b+(l.length*(b+(w.value+w.value))+(w.value+w.value)) by omega]
    apply (h j).bind
    intro x hx
    apply ih.bind
    rintro ⟨Y,t⟩ ⟨hy,ht⟩
    apply (better_bounds (E := E) (w := w) hc (hf j x hx) hy).bind (c := 0)
    rintro U ⟨hu,hx',hy'⟩
    refine ⟨hu,?_⟩
    intro k hk
    dsimp
    by_cases he : k = j
    · rw [he,Function.update_self]
      exact ⟨hx,hx'⟩
    rw [Function.update_of_ne he]
    obtain ⟨hq,hv⟩ := ht k ((List.mem_cons.mp hk).resolve_left he)
    exact ⟨hq,hv.trans hy'⟩

def total (d : Fin m → Limits) : Limits where
  scale := 1 + ∑ j, |(d j).scale|
  charge w n := m*((∑ j, (d j).charge w n)+(w.value+w.value))

lemma total_pos (d : Fin m → Limits) : 0 < (total d).scale :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _)

lemma total_major {d : Fin m → Limits} (h : ∀ j w, Major ((d j).charge w)) (w : Rate) :
    Major ((total d).charge w) :=
  (Major.const m).mul ((Major.sum (fun j => (d j).charge w)
    (fun j => h j w)).add (Major.const _))

lemma total_size (d : Fin m → Limits) {B : ℝ} (hB : 0 < B) (n : ℕ) (j : Fin m) :
    size (d j) n B ≤ size (total d) n B := by
  have h : (d j).scale ≤ (total d).scale :=
    (le_abs_self _).trans ((single_le_sum (f := fun k => |(d k).scale|)
      (fun _ _ => abs_nonneg _) (mem_univ j)).trans (le_add_of_nonneg_left zero_le_one))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr h) (pow_two_nonneg (n:ℝ))) hB.le

end Tight.Exec.DetOuter
#print axioms Tight.Exec.DetOuter.collect_safe
#print axioms Tight.Exec.DetOuter.compareAll_pure
#print axioms Tight.Exec.DetOuter.total_major
