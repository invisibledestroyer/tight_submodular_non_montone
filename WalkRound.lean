import WalkValid
import WalkScoreEnds

/-! Deterministic rounding of a finite associated law on a rational
grid. The rank oracle is used only in the proof. All tests in the
program reduce to independence queries by packing labelled copies. -/
namespace Tight.GridRound
open Finset Exec Sampling DetRound
variable {I Ω R : Type} [DecidableEq I] [Fintype I] [Encodable I]
    [Fintype Ω] [Encodable Ω]

def width (n : ℕ) := 2*Nat.log 2 (n+1)+2

def cost (q n d : ℕ) (w : Rate) :=
  work (n+1) * advanceCost q n d (width n) w

def round [Field R] (rel : R → R → Bool) (p : Ω → ℚ) (Z : Ω → Finset I)
    (l : List I) (q : ℕ) : Prog I R (Finset I) :=
  let z := gridStart q (margQ p Z)
  (walk (advance rel p Z l q) (Fintype.card I+1) z ∅ (frac q z univ)).bind fun out =>
    .done (univ.filter fun i => out.1 (some i) = q)

theorem round_pure [Field R] (rel : R → R → Bool) (p : Ω → ℚ) (Z : Ω → Finset I)
    (l : List I) (q : ℕ) : (round rel p Z l q).Pure :=
  (walk_pure (advance_pure rel p Z l q) _ _ _ _).bind (fun _ => True.intro)

lemma major_width : Major (fun n => 2^width n) := by
  apply ((Major.const (2^2)).mul ((Major.size.add (Major.const 1)).add
    (Major.const 1) |>.pow 2)).le
  intro n
  rw [width,Nat.add_comm _ 2,pow_add,Nat.mul_comm 2,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_add_one _ _) _)

theorem major_cost (q : ℕ) (w : Rate) {D : ℕ → ℕ} (hd : Major D) :
    Major (fun n => cost q n (D n) w) := by
  have hw : Major (fun n => work (n+1)) :=
    ((Major.const 2).mul (Major.size.add (Major.const 1))).le fun _ => Nat.sub_le _ _
  have hp := (Major.const 2).mul (hd.mul (major_width.mul (Major.const w.value)))
  have hl := major_largestCost q w
  exact hw.mul (hl.add (hl.add (hp.add (major_tightCost q w))))

variable {p : Ω → ℚ} {Z : Ω → Finset I} {P : Finset I → Prop} {l : List I}
    {rel : ℝ → ℝ → Bool} {q : ℕ}

theorem round_safe (E : Env I ℝ) (w : Rate) (M : Packing.Independent P)
    (ht : ∀ U, E.test U = true ↔ P U) (hle : ∀ x y, rel x y = true ↔ x ≤ y)
    (hl : Full l) (hf : Compare.Submodular E.value) (hn : ∀ o, 0 ≤ p o) (hu : ∑ o, p o = 1)
    (hc : Associated (fun o => (p o:ℝ)) Z) (hq : 0 < q)
    (hz : Feasible (capacity q E.test) (gridStart q (margQ p Z)))
    (hfull : TightAt (capacity q E.test) (gridStart q (margQ p Z)) univ)
    (he : ∀ i, ((gridStart q (margQ p Z) (some i):ℚ)/q) = margQ p Z i) :
    (round rel p Z l q).Safe E w (cost q (Fintype.card I) (Fintype.card Ω) w)
      (fun U => P U ∧ (∑ o, (p o:ℝ)*E.value (Z o)) ≤ E.value U) := by
  let z := gridStart q (margQ p Z)
  let F := frac q z univ
  let n := Fintype.card I
  have hempty : TightAt (capacity q E.test) z ∅ := by
    have h0 : Packing.rank E.test ∅ = 0 := Nat.eq_zero_of_le_zero (rank_card_le ht ∅)
    simp [TightAt,capacity,originals,h0]
  have hzone : Zone (capacity q E.test) q z F :=
    ⟨∅,univ,empty_subset _,hempty,hfull,by rw [sdiff_empty]⟩
  have hd (A : Finset (Option I)) : q ∣ capacity q E.test A := by
    unfold capacity; split <;> exact dvd_mul_right _ _
  have hpos (o : Ω) : (0:ℝ) ≤ p o := by exact_mod_cast hn o
  have hs := advance_safe (k := width n) w M ht hle hl hf hpos hc hq
  have hready : Ready E.test p Z q z ∅ :=
    ⟨hz,hfull,untouched_start (fun i => (he i).symm)⟩
  have hroom : Room q (width n) z ∅ F := Room.start (by rw [Fintype.card_option]; exact le_rfl)
  have hsize : F.card ≤ n+1 := (card_le_univ F).trans_eq Fintype.card_option
  have hwalk := walk_safe hs hd (n+1) z ∅ F hready hzone hroom hsize
  have hbudget : work F.card * advanceCost q n (Fintype.card Ω) (width n) w ≤
      cost q n (Fintype.card Ω) w := by
    apply Nat.mul_le_mul_right
    unfold work
    omega
  apply (hwalk.mono hbudget (fun _ => id)).bind (c := 0)
  intro o h
  have hfin (i : I) : q ∣ o.1 (some i) := by
    by_cases hi : some i ∈ F
    · exact h.done _ hi
    rw [h.frame.off _ hi]
    exact of_not_not fun hh => hi (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have hgain := h.gain
  unfold reward at hgain
  rw [score_start hl,score_finish hl hpos (by exact_mod_cast hu) h.valid.2.2 hq
    (feasible_le h.valid.1) hfin] at hgain
  exact ⟨independent_end M ht hq h.valid.1,hgain⟩

end Tight.GridRound
#print axioms Tight.GridRound.major_cost
#print axioms Tight.GridRound.round_pure
#print axioms Tight.GridRound.round_safe
