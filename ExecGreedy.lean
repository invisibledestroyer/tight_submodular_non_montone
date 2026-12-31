import ExecMean
import Greedy
import ProductGrad

namespace Tight.Exec
open Tight.Greedy Tight.Outer Finset Tight.Sampling
variable {I R : Type} [DecidableEq I]

def greedyOrder [Zero R] (le : R → R → Bool) (l : List I) (w : I → R) :=
  (l.filter (fun i => !(le (w i) 0))).mergeSort (fun i j => le (w j) (w i))

def scanTests (A : Finset I) : List I → Prog I R (Finset I)
  | [] => .done A
  | i::l => .check (insert i A) fun r =>
      scanTests (if r then insert i A else A) l

def greedy [Zero R] (le : R → R → Bool) (l : List I) (w : I → R) : Prog I R (Finset I) :=
  scanTests ∅ (greedyOrder le l w)

variable {n : ℕ} (M : Mat n) (le : ℝ → ℝ → Bool) (l : List (Fin n))

noncomputable def greedyOut (w : Vec n) := scan M ∅ (greedyOrder le l w)

lemma scan_safe (E : Env (Fin n) R) (ht : ∀ U, E.test U = true ↔ M.ind U)
    (r : Rate) (A : Greedy.Sub n) :
    (scanTests A l).Safe E r (l.length*r.test) (· = scan M A l) := by
  induction l generalizing A with
  | nil => rfl
  | cons i l ih =>
    rw [scanTests,Prog.Safe,List.length_cons,Nat.succ_mul,Nat.add_sub_cancel,scan]
    refine ⟨Nat.le_add_left _ _,?_⟩
    by_cases hi : E.test (insert i A) = true
    · rw [if_pos hi,if_pos ((ht _).mp hi)]
      exact ih _
    rw [if_neg hi,if_neg (mt (ht _).mpr hi)]
    exact ih _

lemma greedy_safe (E : Env (Fin n) ℝ) (ht : ∀ U, E.test U = true ↔ M.ind U)
    (r : Rate) (w : Vec n) :
    (greedy le l w).Safe E r (l.length*r.test) (· = greedyOut M le l w) := by
  apply (scan_safe M (greedyOrder le l w) E ht r ∅).mono _ (fun _ => id)
  apply Nat.mul_le_mul_right
  rw [greedyOrder,List.length_mergeSort]
  exact List.length_filter_le _ _

variable (hc : ∀ x y, le x y = true ↔ x ≤ y) (hl : Full l)
include hc hl

lemma greedy_opt (w : Vec n) (b : Greedy.Sub n) (hb : M.ind b) :
    M.ind (greedyOut M le l w) ∧ ∑ i ∈ b, w i ≤ ∑ i ∈ greedyOut M le l w, w i := by
  let rel := fun i j => le (w j) (w i)
  have htr (i j k : Fin n) (h : rel i j = true) (h' : rel j k = true) : rel i k = true :=
    (hc _ _).mpr (((hc _ _).mp h').trans ((hc _ _).mp h))
  have htot (i j : Fin n) : (rel i j || rel j i) = true := by
    simpa [rel,hc] using le_total (w j) (w i)
  have hs : (greedyOrder le l w).Pairwise fun i j => w j ≤ w i := by
    simpa [rel,greedyOrder,hc] using List.pairwise_mergeSort (le := rel) htr htot
      (l.filter (fun i => !(le (w i) 0)))
  have he (i) : i ∈ greedyOrder le l w ↔ 0 < w i := by
    simp only [greedyOrder,List.mem_mergeSort,List.mem_filter,hl.2 i,true_and,Bool.not_eq_true']
    rw [← Bool.not_eq_true,hc,not_le]
  let t := ∑ i, |w i|
  have hu (i : Fin n) : w i ≤ t :=
    (le_abs_self _).trans (single_le_sum (f := fun j => |w j|)
      (fun _ _ => abs_nonneg _) (mem_univ i))
  have eq : capped w b t = ∑ i ∈ b, w i := sum_congr rfl fun i _ => min_eq_left (hu i)
  have hz := scan_spec M w _ b hb hs (fun i hi => (he i).mp hi) ∅ M.empty
    (fun i _ _ => (he i).mpr) t (sum_nonneg fun _ _ => abs_nonneg _) (fun i _ => hu i)
  simpa [greedyOut,eq] using hz

noncomputable def region : Region n where
  mem := Hull M
  start := (Greedy.region M).start
  cube _ := cube M
  convex := (Greedy.region M).convex
  best w := Greedy.vertex (greedyOut M le l w)
  valid w := Hull.point (greedy_opt M le l hc hl w ∅ M.empty).1
  optimal w x y hy := by
    apply (hull_optimal M w x y hy).trans
    rw [vertex_gap,vertex_gap]
    exact sub_le_sub (greedy_opt M le l hc hl w _ (optimal M w ∅ M.empty).1).2 le_rfl

end Tight.Exec
#print axioms Tight.Exec.greedy_safe
#print axioms Tight.Exec.region
