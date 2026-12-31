import ExecMean
import PackScan
import PackPair

namespace Tight.Packing
open Tight.Exec Tight.Sampling Tight.Compare
variable {I R : Type} [DecidableEq I]

def merge (l : List I) (a b : ℚ) : ℕ → Finset I → Finset I → Prog I R (Finset I)
  | 0, A, _ => .done A
  | k+1, A, B =>
    if A = B then .done A else
    (plan A B l).bind fun z => .toss (b/(a+b)) fun r =>
      if r then merge l a b k z.1 B else merge l a b k A z.2

variable {P : Finset I → Prop} {E : Env I R} {l : List I} {a b : ℚ}
  {A B : Finset I} {k : ℕ} (M : Independent P) (ht : ∀ U, E.test U = true ↔ P U)
  (hl : Full l) (ha : 0 < a) (hb : 0 < b)

def stepCost (w : Rate) (n : ℕ) := planCost w n + w.coin

include M ht hl ha hb
lemma merge_safe (w : Rate) (hA : P A) (hB : P B) (hk : (diff A B).card ≤ k) :
    (merge l a b k A B).Safe E w (k * stepCost w l.length) P := by
  induction k generalizing A B with
  | zero => exact hA
  | succ k ih =>
    rw [merge]
    split
    · exact hA
    rename_i hn
    obtain ⟨hd,h₁,h₂⟩ := proposal_spec E.test l A B M ht hl.2 hA hB hn
    rw [Nat.succ_mul,show k * stepCost w l.length + stepCost w l.length =
      planCost w l.length + (w.coin + k * stepCost w l.length) by unfold stepCost; omega]
    apply (plan_safe A B E w l).bind
    rintro z rfl
    rw [Prog.Safe,Nat.add_sub_cancel_left]
    refine ⟨div_nonneg hb.le (add_pos ha hb).le,
      (div_le_one (add_pos ha hb)).mpr (le_add_of_nonneg_left ha.le),Nat.le_add_right _ _,?_⟩
    rintro (_|_)
    · exact ih hA h₂ (Nat.le_of_lt_succ (hd.right.trans_le hk))
    exact ih h₁ hB (Nat.le_of_lt_succ (hd.left.trans_le hk))

theorem merge_mean {f : Finset I → ℝ} (hf : Submodular f) (w : I → ℝ)
    (hz : ∀ X Y, P X → P Y → ProbVec (pair w a b X Y))
    (hA : P A) (hB : P B) (hk : (diff A B).card ≤ k) :
    draw l (pair w a b A B) f ≤
      (merge l a b k A B).mean E (fun U => draw l (pair w a b U U) f) := by
  induction k generalizing A B with
  | zero =>
    rw [diff_zero (Nat.eq_zero_of_le_zero hk),merge,Prog.mean]
  | succ k ih =>
    rw [merge]
    split
    · rename_i he
      rw [he,Prog.mean]
    rename_i hn
    obtain ⟨hd,h₁,h₂⟩ := proposal_spec E.test l A B M ht hl.2 hA hB hn
    rw [(plan_safe A B E ⟨0,0,0⟩ l).fixed,Prog.mean]
    have ha' : (0:ℝ) < a := by exact_mod_cast ha
    have hb' : (0:ℝ) < b := by exact_mod_cast hb
    have he : 1 - (b:ℝ)/((a:ℝ)+b) = (a:ℝ)/((a:ℝ)+b) := by
      have hp := add_pos ha' hb'
      field_simp
      ring
    rw [Rat.cast_div,Rat.cast_add,he]
    refine (hd.value hl hf ha' hb' (hz A B hA hB)).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left
      (ih h₁ hB (Nat.le_of_lt_succ (hd.left.trans_le hk))) (div_nonneg hb'.le (add_pos ha' hb').le))
      (mul_le_mul_of_nonneg_left
      (ih hA h₂ (Nat.le_of_lt_succ (hd.right.trans_le hk))) (div_nonneg ha'.le (add_pos ha' hb').le))

end Tight.Packing
#print axioms Tight.Packing.merge_safe
#print axioms Tight.Packing.merge_mean
