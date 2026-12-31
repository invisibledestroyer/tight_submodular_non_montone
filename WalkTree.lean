import WalkSplit
import WalkMarks
import WalkPair

/-! The recursion has depth at most |E| and at most 2|E|-1 nonempty calls.
The exact same global state is threaded through both children. -/
namespace Tight.GridRound
open Finset Exec
variable {V I R : Type} [DecidableEq V]
    {q k : ℕ} {r : Finset V → ℕ} {E A B : Finset V}
    {z y v t : V → ℕ} {S T W U : Finset V}

def work (n : ℕ) := 2*n-1

lemma Parts.sizes (h : Parts r q z E A B) :
    A.card ≤ B.card ∧ B.card < E.card ∧ 1 + (work A.card + work B.card) ≤ work E.card := by
  have hc := card_union_of_disjoint h.disj
  rw [h.cover] at hc
  have hu : (frac q z E).card ≤ E.card := card_le_card (filter_subset _ _)
  unfold work
  have := h.small
  have := h.drops
  omega

lemma Parts.sub (h : Parts r q z E A B) : A ⊆ E ∧ B ⊆ E := by
  have hh : A ∪ B ⊆ E := h.cover ▸ filter_subset _ _
  exact ⟨subset_union_left.trans hh,subset_union_right.trans hh⟩

lemma Parts.finish (h : Parts r q y E A B) (ha : Local A y T v W) (hb : Local B v W t U)
    (h1 : ∀ x ∈ A, q ∣ v x) (h2 : ∀ x ∈ B, q ∣ t x) : ∀ x ∈ E, q ∣ t x := by
  intro x hx
  by_cases hB : x ∈ B
  · exact h2 x hB
  rw [hb.off x hB]
  by_cases hA : x ∈ A
  · exact h1 x hA
  rw [ha.off x hA]
  by_contra hn
  have he : x ∈ frac q y E := mem_filter.mpr ⟨hx,hn⟩
  rw [← h.cover] at he
  exact hB ((mem_union.mp he).resolve_left hA)

structure Fork (V : Type) where
  point : V → ℕ
  marked : Finset V
  small : Finset V
  large : Finset V

abbrev Step (I R V : Type) :=
  (V → ℕ) → Finset V → Finset V → V → V → Prog I R (Fork V)

abbrev StateOK (V : Type) := (V → ℕ) → Finset V → Prop
abbrev Value (V : Type) := (V → ℕ) → Finset V → ℝ

structure Advance (r : Finset V → ℕ) (q : ℕ) (ok : StateOK V) (val : Value V)
    (z : V → ℕ) (S E : Finset V) (f : Fork V) : Prop where
  valid : ok f.point f.marked
  gain : val z S ≤ val f.point f.marked
  frame : Local E z S f.point f.marked
  count : (f.marked ∩ E).card ≤ 2
  parts : Parts r q f.point E f.small f.large

structure Complete (q : ℕ) (ok : StateOK V) (val : Value V)
    (z : V → ℕ) (S E : Finset V) (out : (V → ℕ) × Finset V) : Prop where
  valid : ok out.1 out.2
  gain : val z S ≤ val out.1 out.2
  frame : Local E z S out.1 out.2
  done : ∀ x ∈ E, q ∣ out.1 x

variable [Fintype V] [Encodable V]

def walk (next : Step I R V) : ℕ → (V → ℕ) → Finset V → Finset V →
    Prog I R ((V → ℕ) × Finset V)
  | 0,z,S,_ => .done (z,S)
  | n+1,z,S,E =>
    match choosePair E S with
    | none => .done (z,S)
    | some (i,j) => (next z S E i j).bind fun f =>
        (walk next n f.point f.marked f.small).bind fun a =>
        walk next n a.1 a.2 f.large

theorem walk_pure {next : Step I R V} (hp : ∀ z S E i j, (next z S E i j).Pure)
    (n : ℕ) (z : V → ℕ) (S E : Finset V) : (walk next n z S E).Pure := by
  induction n generalizing z S E with
  | zero => exact True.intro
  | succ n ih =>
    rw [walk]
    split
    · exact True.intro
    exact (hp _ _ _ _ _).bind fun _ => (ih _ _ _).bind fun _ => ih _ _ _

end Tight.GridRound
#print axioms Tight.GridRound.Parts.finish
#print axioms Tight.GridRound.walk_pure
