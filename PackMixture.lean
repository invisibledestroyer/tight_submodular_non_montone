import PackMerge
import ProductStage

namespace Tight.Packing
open Tight.Sampling Tight.Exec Tight.FiniteLP
variable {I : Type} [DecidableEq I] {P : Finset I → Prop}

abbrev Mixture (I : Type) := List (ℚ × Finset I)

def total : Mixture I → ℚ
  | [] => 0
  | (a,_)::L => a + total L

def coord : Mixture I → I → ℚ
  | [], _ => 0
  | (a,A)::L, e => (if e ∈ A then a else 0) + coord L e

def Valid (P : Finset I → Prop) (L : Mixture I) : Prop :=
  ∀ z ∈ L, 0 < z.1 ∧ P z.2

variable {L : Mixture I} {a b : ℚ} {A B : Finset I}

lemma valid_cons : Valid P ((a,A)::L) ↔ 0 < a ∧ P A ∧ Valid P L := by
  simp only [Valid,List.forall_mem_cons,and_assoc]

lemma Valid.cube (h : Valid P L) (e : I) : 0 ≤ coord L e ∧ coord L e ≤ total L := by
  induction L with
  | nil => simp [total,coord]
  | cons z L ih =>
    rcases z with ⟨a,A⟩
    obtain ⟨ha,_,ht⟩ := valid_cons.mp h
    obtain ⟨hl,hu⟩ := ih ht
    rw [coord,total]
    split
    · exact ⟨add_nonneg ha.le hl,add_le_add le_rfl hu⟩
    exact ⟨add_nonneg le_rfl hl,add_le_add ha.le hu⟩

noncomputable def vector (L : Mixture I) (e : I) : ℝ := coord L e

lemma Valid.prob (h : Valid P L) (ht : total L = 1) : ProbVec (vector L) := by
  intro e
  unfold vector
  exact_mod_cast And.intro (h.cube e).1 ((h.cube e).2.trans_eq ht)

lemma vector_cons (L : Mixture I) (a : ℚ) (A : Finset I) (e : I) :
    vector ((a,A)::L) e = (a:ℝ)*vertex A e + vector L e := by
  by_cases he : e ∈ A <;> simp [vector,coord,vertex,he]

lemma vector_pair (L : Mixture I) (a b : ℚ) (A B : Finset I) :
    vector ((a,A)::(b,B)::L) = pair (vector L) a b A B := by
  funext e
  rw [vector_cons,vector_cons,pair]
  ring

lemma vector_merge (L : Mixture I) (a b : ℚ) (U : Finset I) :
    vector ((a+b,U)::L) = pair (vector L) a b U U := by
  funext e
  rw [vector_cons,pair,Rat.cast_add]
  ring

structure Combo (P : Finset I → Prop) where
  items : Mixture I
  ok : Valid P items
  unit : total items = 1

def Combo.point (m : Combo P) : Point I where
  x := coord m.items
  lo i := (m.ok.cube i).1
  hi i := (m.ok.cube i).2.trans_eq m.unit

end Tight.Packing
#print axioms Tight.Packing.Valid.prob
#print axioms Tight.Packing.Combo.point
