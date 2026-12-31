import FairBall
import Mathlib.Logic.Equiv.Finset

/-! Enumerate the admissible grid by remaining absolute budget. The
recursion never visits a prefix whose absolute sum is already too large. -/
namespace Tight.Fair.Ball
open Finset
variable {J : Type} [Fintype J] [DecidableEq J] {N : ℕ}

lemma decode_bound (c : Digit N) : (decode c).natAbs ≤ N := by
  rcases c with _|⟨_|_,i⟩
  · simp [decode]
  all_goals rw [decode]; omega

def enumerate : List J → ℕ → Finset (J → ℤ)
  | [], _ => {fun _ => 0}
  | j::l, n => univ.biUnion fun c : Digit n =>
    (enumerate l (n-(decode c).natAbs)).image fun y => Function.update y j (decode c)

lemma mem_enumerate (l : List J) (hl : l.Nodup) (n : ℕ) (x : J → ℤ) :
    x ∈ enumerate l n ↔
      (∑ j ∈ l.toFinset, (x j).natAbs) ≤ n ∧ ∀ j, j ∉ l → x j = 0 := by
  induction l generalizing n x with
  | nil => simp [enumerate,funext_iff]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hi' : i ∉ l.toFinset := by simpa using hi
    have hsum (y : J → ℤ) (t : ℤ) :
        (∑ j ∈ l.toFinset, (Function.update y i t j).natAbs) =
          ∑ j ∈ l.toFinset, (y j).natAbs := by
      apply sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i from fun he => hi' (he ▸ hj))]
    rw [enumerate,List.toFinset_cons,sum_insert hi']
    constructor
    · intro hx
      obtain ⟨c,_,hc⟩ := mem_biUnion.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
      obtain ⟨hm,hz⟩ := (ih hl _ y).mp hy
      rw [Function.update_self,hsum]
      refine ⟨by have := decode_bound c; omega,?_⟩
      intro j hj
      obtain ⟨hne,hj'⟩ := not_or.mp (mt List.mem_cons.mpr hj)
      rw [Function.update_of_ne hne,hz j hj']
    rintro ⟨hm,hz⟩
    have hb : (x i).natAbs ≤ n := (Nat.le_add_right _ _).trans hm
    refine mem_biUnion.mpr ⟨encode (x i) hb,mem_univ _,?_⟩
    rw [decode_encode]
    refine mem_image.mpr ⟨Function.update x i 0,(ih hl _ _).mpr ?_,?_⟩
    · rw [hsum]
      refine ⟨by omega,?_⟩
      intro j hj
      by_cases he : j = i
      · subst j
        exact Function.update_self _ _ _
      rw [Function.update_of_ne he,hz _ (by simp [he,hj])]
    simp

variable (J) [Encodable J] (L : ℕ)

def grid : Finset (J → ℤ) := enumerate (Encodable.sortedUniv J) (L * Fintype.card J)

lemma mem_grid (x : J → ℤ) :
    x ∈ grid J L ↔ ∑ j, (x j).natAbs ≤ L * Fintype.card J := by
  simp [grid,mem_enumerate _ (Encodable.sortedUniv_nodup _)]

def finite : Fintype (ball J L) := Fintype.subtype (grid J L) (mem_grid J L)

theorem grid_card : (grid J L).card ≤ (3*2^L)^Fintype.card J := by
  let g : ↥(grid J L) → ball J L := fun x => ⟨x.val,(mem_grid J L _).mp x.property⟩
  have hg : Function.Injective g := fun _ _ h =>
    Subtype.ext (congrArg (fun v : ball J L => v.val) h)
  exact (Fintype.card_coe _).symm.le.trans ((Fintype.card_le_of_injective g hg).trans
    (ball_bound _ _))

end Tight.Fair.Ball
#print axioms Tight.Fair.Ball.mem_grid
#print axioms Tight.Fair.Ball.grid_card
