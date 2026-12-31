import WalkDivide
import WalkScoreProg
import WalkPackPoint

namespace Tight.GridRound
open Finset Exec Sampling
variable {I Ω R : Type} [DecidableEq I] [Fintype I] [Encodable I]
    [Fintype Ω] [Encodable Ω]

/-- If the forward or backward step is blocked, split directly. Otherwise
compare the two endpoints on the original global outcome list. -/
def branch [Field R] (rel : R → R → Bool) (p : Ω → ℚ) (Z : Ω → Finset I) (l : List I)
    (q : ℕ) (z : Option I → ℕ) (S E : Finset (Option I)) (i j : Option I) (a b : ℕ) :
    Prog I R (Fork (Option I)) :=
  if a = 0 then divide q z S E i
  else if b = 0 then divide q z S E j
  else (pickProg rel p Z l q S z i j a b).bind fun y =>
    divide q y (insert i (insert j S)) E (if z i < y i then i else j)

def advance [Field R] (rel : R → R → Bool) (p : Ω → ℚ) (Z : Ω → Finset I) (l : List I)
    (q : ℕ) : Step I R (Option I) := fun z S E i j =>
  (probeLargest q z i j).bind fun a =>
  (probeLargest q z j i).bind fun b =>
  branch rel p Z l q z S E i j a b

def advanceCost (q n d k : ℕ) (w : Rate) :=
  largestCost q n w + (largestCost q n w + (pickCost d k w + tightCost q n w))

theorem advance_pure [Field R] (rel : R → R → Bool) (p : Ω → ℚ) (Z : Ω → Finset I)
    (l : List I) (q : ℕ) (z : Option I → ℕ) (S E : Finset (Option I)) (i j : Option I) :
    (advance rel p Z l q z S E i j).Pure := by
  apply (probeLargest_pure _ _ _ _).bind
  intro a
  apply (probeLargest_pure _ _ _ _).bind
  intro b
  rw [branch]
  split
  · exact divide_pure
  split
  · exact divide_pure
  exact (pick_pure _ _ _ _ _ _ _ _ _ _ _).bind fun _ => divide_pure

def Ready (test : Finset I → Bool) (p : Ω → ℚ) (Z : Ω → Finset I) (q : ℕ) :
    StateOK (Option I) := fun z S =>
  Feasible (capacity q test) z ∧ TightAt (capacity q test) z univ ∧
    Untouched (fun o => (p o:ℝ)) Z q S z

noncomputable def reward (p : Ω → ℚ) (Z : Ω → Finset I) (l : List I)
    (f : Finset I → ℝ) (q : ℕ) : Value (Option I) := fun z S =>
  score (fun o => (p o:ℝ)) Z l f q S z

variable {env : Env I ℝ} {P : Finset I → Prop} {p : Ω → ℚ} {Z : Ω → Finset I}
    {l : List I} {q : ℕ} {z y : Option I → ℕ} {S E T : Finset (Option I)} {i j : Option I}

lemma after_safe (M : Packing.Independent P) (ht : ∀ U, env.test U = true ↔ P U)
    (w : Rate) (hz : Ready env.test p Z q z S) (he : Zone (capacity q env.test) q z E)
    (hij : GoodPair E S i j)
    (hl : Local E z S y T) (hy : Feasible (capacity q env.test) y)
    (hm : Untouched (fun o => (p o:ℝ)) Z q T y)
    (hg : reward p Z l env.value q z S ≤ reward p Z l env.value q y T)
    (hc : (T ∩ E).card ≤ 2)
    (hb : ¬q ∣ y i → ¬q ∣ y j → ¬Feasible (capacity q env.test) (move y i j 1)) :
    (divide q y T E i).Safe env w (tightCost q (Fintype.card I) w)
      (Advance (capacity q env.test) q (Ready env.test p Z q) (reward p Z l env.value q) z S E) := by
  have hu := hl.tight hz.2.1 (.inl (subset_univ E))
  apply (divide_safe M ht w hy hu (he.part hl) hij.hi hij.hj hij.ne hb T).mono le_rfl
  intro f hf
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hf.1,hf.2.1]; exact ⟨hy,hu,hm⟩
  · rw [hf.1,hf.2.1]; exact hg
  · rw [hf.1,hf.2.1]; exact hl
  · rw [hf.2.1]; exact hc
  · rw [hf.1]; exact hf.2.2

end Tight.GridRound
#print axioms Tight.GridRound.after_safe
