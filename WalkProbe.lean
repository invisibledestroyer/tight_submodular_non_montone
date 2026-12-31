import WalkPack
import WalkTight
import WalkExtreme

/-! Batching the bounded transfer scans and one-unit donor tests.
The mathematical specification uses capBool. Only checkCap is called
in the programs. -/
namespace Tight.GridRound
open Finset Tight.Exec
variable {I J R : Type} [DecidableEq I] [Fintype I] [DecidableEq J]

noncomputable def capBool (q : ℕ) (test : Finset I → Bool) (z : Option I → ℕ) : Bool := by
  classical
  exact decide (Feasible (capacity q test) z)

lemma capBool_iff (q : ℕ) (test : Finset I → Bool) (z : Option I → ℕ) :
    capBool q test z = true ↔ Feasible (capacity q test) z := by simp [capBool]

variable [Encodable I]

def queryCaps (q : ℕ) (f : J → Option I → ℕ) : List J → Prog I R (J → Bool)
  | [] => .done fun _ => false
  | j::l => (checkCap q (f j)).bind fun b =>
    (queryCaps q f l).bind fun t => .done (Function.update t j b)

theorem queryCaps_pure (q : ℕ) (f : J → Option I → ℕ) (l : List J) :
    (queryCaps q f l (R := R)).Pure := by
  induction l with
  | nil => exact True.intro
  | cons j l ih =>
    rw [queryCaps]
    exact (checkCap_pure _ _).bind fun _ => ih.bind fun _ => True.intro

def probeLargest (q : ℕ) (z : Option I → ℕ) (i j : Option I) : Prog I R ℕ :=
  (queryCaps q (move z i j) (List.range (q+1))).bind fun t =>
    .done (scanMax (min q (z j)) t)

def probeTight (q : ℕ) (z : Option I → ℕ) (i : Option I) (S : Finset (Option I)) :
    Prog I R (Finset (Option I)) :=
  (queryCaps q (fun j => move z i j 1) (Encodable.sortedUniv (Option I))).bind fun t =>
    .done (S.filter (fun j => decide (j = i) || t j))

theorem probeLargest_pure (q : ℕ) (z : Option I → ℕ) (i j : Option I) :
    (probeLargest q z i j (R := R)).Pure :=
  (queryCaps_pure _ _ _).bind fun _ => True.intro

theorem probeTight_pure (q : ℕ) (z : Option I → ℕ) (i : Option I) (S : Finset (Option I)) :
    (probeTight q z i S (R := R)).Pure :=
  (queryCaps_pure _ _ _).bind fun _ => True.intro

def largestCost (q n : ℕ) (w : Rate) := (q+1)*gridCost q n w
def tightCost (q n : ℕ) (w : Rate) := (n+1)*gridCost q n w

theorem major_largestCost (q : ℕ) (w : Rate) : Major (fun n => largestCost q n w) :=
  (Major.const _).mul (major_gridCost q w)

theorem major_tightCost (q : ℕ) (w : Rate) : Major (fun n => tightCost q n w) :=
  (Major.size.add (Major.const 1)).mul (major_gridCost q w)

variable {P : Finset I → Prop} {E : Env I R}
    (M : Packing.Independent P) (ht : ∀ U, E.test U = true ↔ P U)
include M ht

theorem queryCaps_safe (q : ℕ) (f : J → Option I → ℕ) (l : List J) (w : Rate) :
    (queryCaps q f l).Safe E w (l.length * gridCost q (Fintype.card I) w)
      (fun t => ∀ j ∈ l, t j = capBool q E.test (f j)) := by
  induction l with
  | nil => simp [queryCaps,Prog.Safe]
  | cons j l ih =>
    rw [queryCaps,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply (checkCap_safe M ht q (f j) w).bind
    intro b hb
    apply ih.bind (c := 0)
    intro t ht' k hk
    by_cases he : k = j
    · rw [he,Function.update_self]
      exact Bool.eq_iff_iff.mpr (hb.trans (capBool_iff _ _ _).symm)
    rw [Function.update_of_ne he]
    exact ht' k ((List.mem_cons.mp hk).resolve_left he)

theorem probeLargest_safe (q : ℕ) (z : Option I → ℕ) (i j : Option I) (w : Rate) :
    (probeLargest q z i j).Safe E w (largestCost q (Fintype.card I) w)
      (· = largest q (capBool q E.test) z i j) := by
  have h := queryCaps_safe M ht q (move z i j) (List.range (q+1)) w
  rw [List.length_range] at h
  apply h.bind (c := 0)
  intro t ht'
  apply scanMax_congr
  exact fun k hk => ht' k (List.mem_range.mpr
    (Nat.lt_succ_of_le (hk.trans (min_le_left _ _))))

theorem probeTight_safe (q : ℕ) (z : Option I → ℕ) (i : Option I) (S : Finset (Option I))
    (w : Rate) : (probeTight q z i S).Safe E w (tightCost q (Fintype.card I) w)
      (· = findTight (capBool q E.test) z S i) := by
  have h := queryCaps_safe M ht q (fun j => move z i j 1) (Encodable.sortedUniv (Option I)) w
  rw [Encodable.length_sortedUniv,Fintype.card_option] at h
  apply h.bind (c := 0)
  intro t ht'
  rw [Prog.Safe,findTight]
  exact filter_congr fun j _ => by rw [ht' j (Encodable.mem_sortedUniv _)]

end Tight.GridRound
#print axioms Tight.GridRound.probeLargest_pure
#print axioms Tight.GridRound.probeTight_pure
#print axioms Tight.GridRound.probeLargest_safe
#print axioms Tight.GridRound.probeTight_safe
#print axioms Tight.GridRound.major_largestCost
#print axioms Tight.GridRound.major_tightCost
