import LocalMoveVector
import DenseArmPrefix

/-! Deterministic prefix queries. The value already read at the preceding
prefix is retained when extending the prefix by the next element. -/
namespace Tight.DenseArm
open Exec
variable {I R J α : Type}

section Chain
variable [DecidableEq I] [Field R] (q : Finset I → Prog I R R) (γ : ℚ)

def chainTail : List I → Finset I → R → Prog I R (I → R)
  | [], _, _ => .done 0
  | i::l, U, y => (q (insert i U)).bind fun z =>
    (chainTail l (insert i U) z).bind fun tail =>
      .done (fun j => if i = j then γ⁻¹ • (z-y) else tail j)

def chain (l : List I) : Prog I R (I → R) :=
  (q ∅).bind fun y => chainTail q γ l ∅ y

theorem chain_pure (h : ∀ U, (q U).Pure) (l : List I) : (chain q γ l).Pure := by
  apply (h ∅).bind
  suffices ∀ U y, (chainTail q γ l U y).Pure from this ∅
  induction l with
  | nil => exact fun _ _ => True.intro
  | cons i l ih =>
    intro U y
    rw [chainTail]
    exact (h _).bind fun z => (ih _ z).bind fun _ => True.intro

theorem chain_safe {E : Env I ℝ} {w : Rate} {b : ℕ}
    {Q : Finset I → Prog I ℝ ℝ} {k : Finset I → ℝ}
    (h : ∀ U, (Q U).Safe E w b (· = k U)) (l : List I) :
    (chain Q γ l).Safe E w ((l.length+1)*b) (· = scaled k (γ:ℝ) l) := by
  rw [chain,Nat.succ_mul,Nat.add_comm]
  apply (h ∅).bind
  rintro _ rfl
  suffices ∀ U, (chainTail Q γ l U (k U)).Safe E w (l.length*b)
      (· = fun i => price k U l i / (γ:ℝ)) from this ∅
  induction l with
  | nil =>
    intro U
    rw [chainTail,Prog.Safe]
    ext i
    simp [price]
  | cons i l ih =>
    intro U
    rw [chainTail,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply (h _).bind
    rintro _ rfl
    apply (ih _).bind (c := 0)
    rintro _ rfl
    rw [Prog.Safe]
    ext j
    by_cases hi : i = j <;> simp [price,hi,Rat.smul_def,div_eq_mul_inv,mul_comm]

end Chain

section Batch
variable [DecidableEq J] [Zero α] (q : J → Prog I R α)

def batch : List J → Prog I R (J → α)
  | [] => .done 0
  | j::l => (q j).bind fun v => (batch l).bind fun t => .done (Function.update t j v)

theorem batch_pure (h : ∀ j, (q j).Pure) (l : List J) : (batch q l).Pure := by
  induction l with
  | nil => exact True.intro
  | cons j l ih =>
    rw [batch]
    exact (h j).bind fun _ => ih.bind fun _ => True.intro

theorem batch_safe {E : Env I R} {w : Rate} {b : ℕ} {v : J → α}
    (h : ∀ j, (q j).Safe E w b (· = v j)) (l : List J) (hl : ∀ j, j ∈ l) :
    (batch q l).Safe E w (l.length*b) (· = v) := by
  have aux (L : List J) : (batch q L).Safe E w (L.length*b)
      (fun t => ∀ j ∈ L, t j = v j) := by
    induction L with
    | nil => simp [batch,Prog.Safe]
    | cons j L ih =>
      rw [batch,List.length_cons,Nat.succ_mul,Nat.add_comm]
      apply (h j).bind
      rintro _ rfl
      apply ih.bind (c := 0)
      intro t ht
      rw [Prog.Safe]
      intro i hi
      by_cases hij : i = j
      · rw [hij,Function.update_self]
      rw [Function.update_of_ne hij]
      exact ht i ((List.mem_cons.mp hi).resolve_left hij)
  exact (aux l).mono le_rfl (fun t ht => funext fun i => ht i (hl i))

end Batch
end Tight.DenseArm
#print axioms Tight.DenseArm.chain_safe
#print axioms Tight.DenseArm.chain_pure
#print axioms Tight.DenseArm.batch_safe
