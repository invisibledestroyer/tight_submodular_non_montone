import PackCircuit

namespace Tight.Packing
open Finset

abbrev Layers (I J : Type) := J → Finset I

variable {I J : Type} [DecidableEq I] [Fintype J] {P : Finset I → Prop}

def copies (U : Layers I J) (x : I) : ℕ := ∑ j, if x ∈ U j then 1 else 0

structure Packed (P : Finset I → Prop) (A : Finset I) (U : Layers I J) : Prop where
  ind : ∀ j, P (U j)
  count : ∀ x, copies U x = if x ∈ A then 1 else 0

/-- One additional occurrence at i, not necessarily disjoint until the source
is reached. On D the old members of every layer are preserved. -/
structure Extra (P : Finset I → Prop) (U : Layers I J) (D : Finset I) (i : I)
    (W : Layers I J) : Prop where
  ind : ∀ j, P (W j)
  count : ∀ x, copies W x = copies U x + if x = i then 1 else 0
  keep : ∀ j x, x ∈ D → x ∈ U j → x ∈ W j
  fresh : ∀ j x, x ∈ D → x ≠ i → x ∈ W j → x ∈ U j

variable {A D : Finset I} {U W : Layers I J} {i : I}

lemma Packed.inside (h : Packed P A U) (j : J) : U j ⊆ A := by
  intro x hx
  by_contra hn
  have hh := single_le_sum (s := univ) (f := fun j => if x ∈ U j then 1 else (0:ℕ))
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  rw [← copies,h.count,if_neg hn] at hh
  simp [hx] at hh

lemma Packed.tally (h : Packed P A U) (S : Finset I) :
    (∑ j, (S ∩ U j).card) = (S ∩ A).card := by
  simp only [← filter_mem_eq_inter,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => h.count x

lemma Extra.finish (h : Extra P U D i W) (ha : Packed P A U) (hi : i ∉ A) :
    Packed P (insert i A) W := by
  refine ⟨h.ind,fun x => ?_⟩
  rw [h.count,ha.count]
  by_cases he : x = i
  · subst x; simp [hi]
  simp [he]

variable [DecidableEq J]

lemma copies_update (U : Layers I J) (j : J) (C : Finset I) (x : I) :
    copies (Function.update U j C) x + (if x ∈ U j then 1 else 0) =
      copies U x + (if x ∈ C then 1 else 0) := by
  unfold copies
  rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase univ (fun k => if x ∈ U k then 1 else 0)
    (mem_univ j),Function.update_self]
  have he : (∑ k ∈ univ.erase j, if x ∈ Function.update U j C k then 1 else (0:ℕ)) =
      ∑ k ∈ univ.erase j, if x ∈ U k then 1 else 0 := by
    apply sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (mem_erase.mp hk).1]
  rw [he]
  omega

lemma sink_extra (h : Packed P A U) (D : Finset I) {j : J} (hi : i ∉ U j)
    (hp : P (insert i (U j))) : Extra P U D i (Function.update U j (insert i (U j))) := by
  constructor
  · intro k
    by_cases he : k = j
    · subst k; rwa [Function.update_self]
    rw [Function.update_of_ne he]; exact h.ind k
  · intro x
    have he := copies_update U j (insert i (U j)) x
    by_cases hx : x = i
    · subst x; simp [hi] at he ⊢; exact he
    simp [hx] at he ⊢
    exact he
  · intro k x _ hx
    by_cases he : k = j
    · subst k; rw [Function.update_self]; exact mem_insert_of_mem hx
    rwa [Function.update_of_ne he]
  intro k x _ hn hx
  by_cases he : k = j
  · subst k; rw [Function.update_self] at hx; exact (mem_insert.mp hx).resolve_left hn
  rwa [Function.update_of_ne he] at hx

end Tight.Packing
#print axioms Tight.Packing.Packed.tally
#print axioms Tight.Packing.sink_extra
