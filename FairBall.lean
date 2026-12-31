import Concentration
import Mathlib.Logic.Encodable.Pi

/-! Integer points of the truncated grid. In the size proof only, encode
each coordinate by a sign and a magnitude. Its Kraft weight is 2^(-|t|). -/
namespace Tight.Fair
open Finset

abbrev ball (J : Type) [Fintype J] (L : ℕ) :=
  { y : J → ℤ // ∑ j, (y j).natAbs ≤ L * Fintype.card J }

namespace Ball
variable {J : Type} [Fintype J] {L N : ℕ}

abbrev Digit (N : ℕ) := Option (Bool × Fin N)

def decode : Digit N → ℤ
  | none => 0
  | some (true,i) => (i.val:ℤ)+1
  | some (false,i) => -((i.val:ℤ)+1)

def encode (t : ℤ) (h : t.natAbs ≤ N) : Digit N :=
  if ht : t = 0 then none else some (decide (0 < t),⟨t.natAbs-1,by omega⟩)

lemma decode_encode (t : ℤ) (h : t.natAbs ≤ N) : decode (encode t h) = t := by
  unfold encode
  split
  · subst t; rfl
  by_cases ht : 0 < t
  · rw [decide_eq_true ht,decode]
    change ((t.natAbs-1 : ℕ):ℤ)+1 = t
    omega
  rw [decide_eq_false ht,decode]
  change -(((t.natAbs-1 : ℕ):ℤ)+1) = t
  omega

lemma coord_bound (y : ball J L) (j : J) : (y.val j).natAbs ≤ L * Fintype.card J :=
  (single_le_sum (f := fun i => (y.val i).natAbs) (fun _ _ => Nat.zero_le _)
    (mem_univ j)).trans y.property

def word (y : ball J L) (j : J) : Digit (L * Fintype.card J) :=
  encode (y.val j) (coord_bound y j)

lemma word_injective : Function.Injective (word (J := J) (L := L)) := by
  intro x y he
  apply Subtype.ext
  funext j
  simpa [word,decode_encode] using congrArg decode (congrFun he j)

end Ball

noncomputable instance ballFintype (J : Type) [Fintype J] (L : ℕ) : Fintype (ball J L) := by
  classical
  exact Fintype.ofInjective Ball.word Ball.word_injective

namespace Ball
variable {J : Type} [Fintype J] {L N : ℕ}

def weight (x : Digit N) : ℚ := (1/2:ℚ)^(decode x).natAbs

lemma weight_nonneg (x : Digit N) : 0 ≤ weight x := by unfold weight; positivity

lemma geometric (N : ℕ) :
    (∑ i : Fin N, (1/2:ℚ)^(i.val+1)) = 1-(1/2:ℚ)^N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    rw [pow_succ]
    ring

lemma weight_sum (N : ℕ) : (∑ i : Digit N, weight i) ≤ 3 := by
  have h (b : Bool) (i : Fin N) : weight (some (b,i)) = (1/2:ℚ)^(i.val+1) := by
    cases b <;> simp [weight,decode] <;> omega
  have h0 : weight (none : Digit N) = 1 := by simp [weight,decode]
  rw [Fintype.sum_option,h0,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [h,geometric]
  linarith only [show 0 ≤ (1/2:ℚ)^N from by positivity]

theorem mass_bound (L : ℕ) (J : Type) [Fintype J] :
    (∑ y : ball J L, (1/2:ℚ)^(∑ j, (y.val j).natAbs)) ≤ 3^Fintype.card J := by
  classical
  let N := L * Fintype.card J
  let W := fun v : J → Digit N => ∏ j, weight (v j)
  calc
    _ = ∑ y : ball J L, W (word y) := by
      apply sum_congr rfl
      intro y _
      simp only [W,weight,word,decode_encode,prod_pow_eq_pow_sum]
    _ = ∑ v ∈ (univ : Finset (ball J L)).image word, W v := by
      rw [sum_image word_injective.injOn]
    _ ≤ ∑ v, W v := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => prod_nonneg fun _ _ => weight_nonneg _)
    _ = ∏ _ : J, ∑ t : Digit N, weight t :=
      (Fintype.prod_sum (fun _ : J => fun t : Digit N => weight t)).symm
    _ ≤ ∏ _ : J, (3:ℚ) := prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => weight_nonneg _))
      (fun _ _ => weight_sum _)
    _ = _ := by rw [prod_const,card_univ]

end Ball

theorem ball_bound (L : ℕ) (J : Type) [Fintype J] :
    Fintype.card (ball J L) ≤ (3 * 2^L)^Fintype.card J := by
  have h := Ball.mass_bound L J
  have hx : (Fintype.card (ball J L):ℚ) * (1/2:ℚ)^(L*Fintype.card J) ≤ 3^Fintype.card J := by
    refine le_trans ?_ h
    rw [← card_univ,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro y _
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) y.property
  rw [div_pow,one_pow,← div_eq_mul_one_div,div_le_iff₀ (by positivity),pow_mul,← mul_pow] at hx
  exact_mod_cast hx

theorem ball_growth (L : ℕ) :
    ∃ b : ℕ, ∀ (J : Type) [Fintype J], Fintype.card (ball J L) ≤ b^Fintype.card J :=
  ⟨3*2^L,ball_bound L⟩

end Tight.Fair
#print axioms Tight.Fair.ball_bound
#print axioms Tight.Fair.ball_growth
