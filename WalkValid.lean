import WalkAdvance
import WalkInduction

/-! Concrete implementation of one nonempty call of the walk. -/
namespace Tight.GridRound
open Finset Sampling Exec

variable {I Ω : Type} [DecidableEq I] [Fintype I] [Encodable I]
    [Fintype Ω] [Encodable Ω] {q k : ℕ}
    {p : Ω → ℚ} {Z : Ω → Finset I} {l : List I}
    {env : Env I ℝ} {P : Finset I → Prop} {rel : ℝ → ℝ → Bool}

theorem advance_safe (w : Rate) (M : Packing.Independent P)
    (ht : ∀ U, env.test U = true ↔ P U) (hle : ∀ x y, rel x y = true ↔ x ≤ y)
    (hl : Full l) (hf : Compare.Submodular env.value) (hn : ∀ o, 0 ≤ (p o:ℝ))
    (hc : DetRound.Associated (fun o => (p o:ℝ)) Z) (hq : 0 < q) :
    ValidStep (advance rel p Z l q) env w
      (advanceCost q (Fintype.card I) (Fintype.card Ω) k w)
      (capacity q env.test) q k (Ready env.test p Z q) (reward p Z l env.value q) := by
  intro z S E i j hz he hr hij
  have ha := largest_spec hz.1 hij.ne (q := q) (fun _ h => feasible_le h)
    (fun _ _ => capBool_iff q env.test _)
  have hb := largest_spec hz.1 hij.ne.symm (q := q) (fun _ h => feasible_le h)
    (fun _ _ => capBool_iff q env.test _)
  rw [advance,advanceCost]
  apply (probeLargest_safe M ht q z i j w).bind
  rintro _ rfl
  apply (probeLargest_safe M ht q z j i w).bind
  rintro _ rfl
  rw [branch]
  split
  · next h =>
    have h' := ha.2.2
    rw [h,move_zero] at h'
    exact (after_safe M ht w hz he hij Local.refl hz.1 hz.2.2 (l := l) le_rfl hr.1 h').mono
      (Nat.le_add_left _ _) (fun _ => id)
  rename_i h1
  split
  · next h =>
    have h' := hb.2.2
    rw [h,move_zero] at h'
    exact (after_safe M ht w hz he hij.flip Local.refl hz.1 hz.2.2 (l := l) le_rfl hr.1 h').mono
      (Nat.le_add_left _ _) (fun _ => id)
  rename_i h2
  have hk := hr.width ⟨i,hij.hi⟩ hij.card hij.out
  apply (pick_safe env w hle hl hf hn hc hz.2.2 hq (feasible_le hz.1) hij.ne
    (Nat.pos_of_ne_zero h1) (Nat.pos_of_ne_zero h2) ha.1 hb.1
    (he.fractional hij.hi) (he.fractional hij.hj) hk).bind
  intro y hy
  obtain ⟨hv,hg,hm⟩ := hy
  rcases hv with rfl|rfl
  · rw [if_pos (by rw [move_self hij.ne]; exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero h1))]
    exact after_safe M ht w hz he hij (Local.transfer hij.hi hij.hj ha.1) ha.2.1 hm hg hij.card ha.2.2
  rw [if_neg (by rw [move_donor hij.ne.symm]; exact not_lt.mpr (Nat.sub_le _ _))]
  have hh := Local.transfer (S := S) hij.hj hij.hi hb.1
  rw [insert_comm] at hh
  exact after_safe M ht w hz he hij.flip hh hb.2.1 hm hg hij.card hb.2.2

end Tight.GridRound
#print axioms Tight.GridRound.advance_safe
