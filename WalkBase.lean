import DetRoundPack
import PackCapacity

/-! Integral coordinates for the tight-set walk. A single auxiliary
coordinate records all unused capacity. -/
namespace Tight.GridRound
open Finset
variable {V I : Type} [DecidableEq V] [DecidableEq I]

def move (z : V → ℕ) (i j : V) (t : ℕ) (x : V) :=
  z x + (if x = i then t else 0) - (if x = j then t else 0)

def Feasible (r : Finset V → ℕ) (z : V → ℕ) := ∀ A, ∑ x ∈ A, z x ≤ r A
def TightAt (r : Finset V → ℕ) (z : V → ℕ) (A : Finset V) := (∑ x ∈ A, z x) = r A
def SubCap (r : Finset V → ℕ) :=
  ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B

def frac (q : ℕ) (z : V → ℕ) (S : Finset V) := S.filter (fun x => ¬ q ∣ z x)

def originals [Fintype I] (A : Finset (Option I)) : Finset I :=
  univ.filter (fun i => some i ∈ A)

def capacity [Fintype I] (q : ℕ) (test : Finset I → Bool) (A : Finset (Option I)) :=
  if none ∈ A then q*Fintype.card I else q*Packing.rank test (originals A)

lemma move_self {z : V → ℕ} {i j : V} (h : i ≠ j) (t : ℕ) :
    move z i j t i = z i + t := by simp [move,h]

lemma move_donor {z : V → ℕ} {i j : V} (h : i ≠ j) (t : ℕ) :
    move z i j t j = z j - t := by simp [move,Ne.symm h]

lemma move_else {z : V → ℕ} {i j x : V} (hi : x ≠ i) (hj : x ≠ j) (t : ℕ) :
    move z i j t x = z x := by simp [move,hi,hj]

lemma mass_move {z : V → ℕ} {i j : V} {t : ℕ} (ht : t ≤ z j) (A : Finset V) :
    (∑ x ∈ A, move z i j t x) + (if j ∈ A then t else 0) =
      (∑ x ∈ A, z x) + (if i ∈ A then t else 0) := by
  have h (x : V) : move z i j t x + (if x = j then t else 0) =
      z x + (if x = i then t else 0) := by
    unfold move
    apply Nat.sub_add_cancel
    split
    · subst x; exact ht.trans (Nat.le_add_right _ _)
    exact Nat.zero_le _
  simpa only [sum_add_distrib,sum_ite_eq',ite_true] using sum_congr (s₁ := A) rfl (fun x _ => h x)

end Tight.GridRound
