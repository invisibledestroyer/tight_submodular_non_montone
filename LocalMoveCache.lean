import LocalMoveProg

/-! One layer configuration U stays fixed throughout one breadth-first
augmenting-path search. Query every insertion and replacement into U once.
The remaining path computation uses the resulting finite table only. -/
namespace Tight.Packing.Oracle
open Finset Tight.Exec

variable {I J G R : Type} [DecidableEq I] [DecidableEq G]
    (π : I → G)

def cache : List (Finset I) → Prog G R (Finset I → Bool)
  | [] => .done (fun _ => false)
  | A::l => .check (A.image π) fun r =>
      (cache l).bind fun tab =>
        .done (fun X => if X = A then decide ((A.image π).card = A.card) && r else tab X)

theorem cache_pure (l : List (Finset I)) :
    (cache π l : Prog G R (Finset I → Bool)).Pure := by
  induction l with
  | nil => exact True.intro
  | cons A l ih =>
    rw [cache,Prog.Pure]
    exact fun _ => ih.bind fun _ => True.intro

theorem cache_safe (l : List (Finset I)) (E : Env G R) (w : Rate) :
    (cache π l).Safe E w (l.length*w.test)
      (fun tab => ∀ A ∈ l, tab A = singleTest π E.test A) := by
  induction l with
  | nil => simp [cache,Prog.Safe]
  | cons A l ih =>
    rw [cache,Prog.Safe,List.length_cons,Nat.succ_mul,Nat.add_sub_cancel]
    refine ⟨Nat.le_add_left _ _,?_⟩
    apply ih.bind (c := 0)
    intro tab ht
    rw [Prog.Safe]
    intro X hx
    dsimp only
    split
    · rename_i he
      subst X
      rfl
    rename_i hn
    exact ht X ((List.mem_cons.mp hx).resolve_left hn)

variable [Fintype I] [Encodable I] [Fintype J] [Encodable J]

def request (U : Layers I J) : I × J × Option I → Finset I
  | (x,j,none) => insert x (U j)
  | (x,j,some v) => insert x ((U j).erase v)

def requests (U : Layers I J) :=
  (Encodable.sortedUniv (I × J × Option I)).map (request U)

def batch (n m : ℕ) := n*(m*(n+1))

lemma requests_length (U : Layers I J) :
    (requests U).length = batch (Fintype.card I) (Fintype.card J) := by
  simp [requests,batch,Fintype.card_option]

variable {t t' : Finset I → Bool} {U : Layers I J}
    (h : ∀ A ∈ requests U, t A = t' A)

include h
lemma accepts_eq (D : Finset I) : accepts t U D = accepts t' U D := by
  funext z
  have he : insert z.1 (U z.2) ∈ requests U :=
    List.mem_map.mpr ⟨(z.1,z.2,none),Encodable.mem_sortedUniv _,rfl⟩
  rw [accepts,accepts,h _ he]

lemma exchange_eq (j : J) (x : I) : exchangeSet t (U j) x = exchangeSet t' (U j) x := by
  apply filter_congr
  intro v _
  have he : insert x ((U j).erase v) ∈ requests U :=
    List.mem_map.mpr ⟨(x,j,some v),Encodable.mem_sortedUniv _,rfl⟩
  rw [h _ he]

lemma grow_eq (D : Finset I) : grow t U D = grow t' U D := by
  ext v
  simp only [mem_grow,exchange_eq h]

lemma reaches_eq (D : Finset I) (v : I) : reaches t U D v = reaches t' U D v := by
  funext z
  simp only [reaches,exchange_eq h]

theorem walk_eq [DecidableEq J] (l : List (I × J)) (k : ℕ) (D : Finset I) :
    walk t l U k D = walk t' l U k D := by
  induction k generalizing D with
  | zero => rfl
  | succ k ih =>
    rw [walk,walk,accepts_eq h,grow_eq h]
    simp only [ih,reaches_eq h]

end Tight.Packing.Oracle
#print axioms Tight.Packing.Oracle.cache_safe
#print axioms Tight.Packing.Oracle.walk_eq
