import FairCodeCount

/-! A concrete enumeration of all words, followed by a greedy scan.
No comparisons of real numbers are used in the construction. -/
namespace Tight.Fair
open Finset
variable {n r m h : ℕ}

def codeWords (m : ℕ) : (r : ℕ) → List (CodeWord r m)
  | 0 => [Fin.elim0]
  | r+1 => (List.finRange m).flatMap fun j =>
    (codeWords m r).map fun u => (Fin.cons j u : Fin (r+1) → Fin m)

theorem mem_codeWords (x : CodeWord r m) : x ∈ codeWords m r := by
  induction r with
  | zero =>
    rw [codeWords,List.mem_singleton]
    exact funext (fun i => Fin.elim0 i)
  | succ r ih =>
    rw [codeWords]
    refine List.mem_flatMap.mpr ⟨x 0,List.mem_finRange _,List.mem_map.mpr
      ⟨fun i => x i.succ,ih _,?_⟩⟩
    funext j
    cases j using Fin.cases <;> simp

theorem length_codeWords (m r : ℕ) : (codeWords m r).length = m^r := by
  induction r with
  | zero => simp [codeWords]
  | succ r ih =>
    have h (l : List (Fin m)) :
        (l.flatMap fun j => (codeWords m r).map fun u =>
          (Fin.cons j u : Fin (r+1) → Fin m)).length = m^r*l.length := by
      induction l with
      | nil => simp
      | cons j l he =>
        rw [List.flatMap_cons,List.length_append,List.length_map,ih,he,List.length_cons,
          Nat.mul_succ,Nat.add_comm]
    rw [codeWords,h,List.length_finRange,pow_succ]

def scanCode (h : ℕ) (F : Finset (Fin n)) (c : Fin n → CodeWord r m)
    (fallback : CodeWord r m) : CodeWord r m :=
  ((codeWords m r).find? (fun x => decide (∀ j ∈ F, (matchSet (c j) x).card < h))).getD fallback

theorem scanCode_spec (hcount : n*(2^r * m^(r-h)) < m^r)
    (F : Finset (Fin n)) (c : Fin n → CodeWord r m) (fallback : CodeWord r m) :
    ∀ j ∈ F, (matchSet (c j) (scanCode h F c fallback)).card < h := by
  unfold scanCode
  cases he : (codeWords m r).find? (fun x => decide (∀ j ∈ F, (matchSet (c j) x).card < h)) with
  | none =>
    obtain ⟨x,hx⟩ := fresh_codeword hcount c F
    exact (List.find?_eq_none.mp he x (mem_codeWords x) (decide_eq_true hx)).elim
  | some x =>
    have hh := List.find?_some he
    exact of_decide_eq_true hh

def greedyCode (h : ℕ) (fallback : CodeWord r m) :
    List (Fin n) → Fin n → CodeWord r m
  | [] => fun _ => fallback
  | j::l =>
    let c := greedyCode h fallback l
    Function.update c j (scanCode h l.toFinset c fallback)

theorem greedyCode_spec (hcount : n*(2^r * m^(r-h)) < m^r)
    (fallback : CodeWord r m) (l : List (Fin n)) :
    ∀ i ∈ l, ∀ j ∈ l, i ≠ j →
      (matchSet (greedyCode h fallback l i) (greedyCode h fallback l j)).card < h := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro i hi j hj hij
    have hs := scanCode_spec hcount l.toFinset (greedyCode h fallback l) fallback
    rw [greedyCode]
    by_cases hia : i = a
    · subst a
      rw [Function.update_self,Function.update_of_ne hij.symm,matchSet_comm]
      exact hs j (List.mem_toFinset.mpr ((List.mem_cons.mp hj).resolve_left hij.symm))
    have hi' := (List.mem_cons.mp hi).resolve_left hia
    by_cases hja : j = a
    · subst a
      rw [Function.update_self,Function.update_of_ne hij]
      exact hs i (List.mem_toFinset.mpr hi')
    rw [Function.update_of_ne hia,Function.update_of_ne hja]
    exact ih i hi' j ((List.mem_cons.mp hj).resolve_left hja) hij

end Tight.Fair
#print axioms Tight.Fair.length_codeWords
#print axioms Tight.Fair.greedyCode_spec
