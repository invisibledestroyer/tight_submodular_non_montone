import FairNoise

/-! Stochastic rounding from the integer lattice to multiples of Q.
Euclidean division is essential for negative coordinates. -/
namespace Tight.Fair
open Finset
variable {Q : ℕ}

def dither (Q : ℕ) (x : ℤ) (t : Fin Q) : ℤ := (x + (t.val:ℤ)) / (Q:ℤ)

lemma dither_spec (hQ : 0 < Q) (x : ℤ) (t : Fin Q) :
    Q*dither Q x t ≤ x+t.val ∧ x+t.val < Q*dither Q x t + Q := by
  have hq : (0:ℤ) < Q := by exact_mod_cast hQ
  have ha := Int.mul_ediv_add_emod (x+(t.val:ℤ)) Q
  have hb := Int.emod_nonneg (x+(t.val:ℤ)) hq.ne'
  have hc := Int.emod_lt_of_pos (x+(t.val:ℤ)) hq
  unfold dither
  omega

private lemma unique_floor {x y a b q : ℤ} (hq : 0 < q)
    (h₁ : q*a ≤ x) (h₂ : y < q*b+q) (h : x ≤ y) : a ≤ b := by
  by_contra! h'
  have hs := mul_le_mul_of_nonneg_left (show b+1 ≤ a by omega) hq.le
  linarith only [hs,h₁,h₂,h]

lemma dither_eq (hQ : 0 < Q) (x y : ℤ) (t : Fin Q)
    (hl : Q*y ≤ x+t.val) (hu : x+t.val < Q*y + Q) : dither Q x t = y := by
  have hq : (0:ℤ) < Q := by exact_mod_cast hQ
  obtain ⟨ha,hb⟩ := dither_spec hQ x t
  exact le_antisymm (unique_floor hq ha hu le_rfl) (unique_floor hq hl hb le_rfl)

theorem dither_mono (Q : ℕ) (t : Fin Q) : Monotone fun x => dither Q x t := by
  intro x y h
  have hQ := Nat.zero_lt_of_lt t.isLt
  exact unique_floor (by exact_mod_cast hQ) (dither_spec hQ x t).1
    (dither_spec hQ y t).2 (by omega)

theorem dither_mono_t (Q : ℕ) (x : ℤ) : Monotone (dither Q x) := by
  intro i j h
  have hQ := Nat.zero_lt_of_lt i.isLt
  exact unique_floor (by exact_mod_cast hQ) (dither_spec hQ x i).1
    (dither_spec hQ x j).2 (by omega)

theorem dither_error (hQ : 0 < Q) (x : ℤ) (t : Fin Q) :
    |x - Q*dither Q x t| ≤ (Q:ℤ) := by
  obtain ⟨hl,hu⟩ := dither_spec hQ x t
  rw [abs_le]
  omega

theorem dither_error_real (hQ : 0 < Q) (x : ℤ) (t : Fin Q) :
    |(x:ℝ) - Q*(dither Q x t:ℝ)| ≤ (Q:ℝ) := by exact_mod_cast dither_error hQ x t

theorem dither_neg (hQ : 0 < Q) (x : ℤ) (t : Fin Q) :
    dither Q (-x) t.rev = -dither Q x t := by
  obtain ⟨hl,hu⟩ := dither_spec hQ x t
  apply dither_eq hQ
  · rw [mul_neg,Fin.val_rev]
    omega
  rw [mul_neg,Fin.val_rev]
  omega

lemma dither_cut (hQ : 0 < Q) (x : ℤ) (t : Fin Q) :
    dither Q x t = x/Q + (1 - if t.val < Q - (x%Q).toNat then 1 else 0) := by
  have hq : (0:ℤ) < Q := by exact_mod_cast hQ
  have ha := Int.mul_ediv_add_emod x (Q:ℤ)
  have hb := Int.emod_nonneg x hq.ne'
  have hc := Int.emod_lt_of_pos x hq
  split
  · rw [sub_self,add_zero]
    apply dither_eq hQ <;> omega
  rw [sub_zero]
  apply dither_eq hQ <;> rw [mul_add,mul_one] <;> omega

/-- Exactly x units of coarse-grid mass over all Q offsets. -/
theorem dither_sum (hQ : 0 < Q) (x : ℤ) : ∑ t : Fin Q, dither Q x t = x := by
  have hq : (0:ℤ) < Q := by exact_mod_cast hQ
  have ha := Int.mul_ediv_add_emod x (Q:ℤ)
  have hb := Int.emod_nonneg x hq.ne'
  have hc := Int.emod_lt_of_pos x hq
  simp only [dither_cut hQ,sum_add_distrib,sum_sub_distrib,← sum_filter,sum_const,
    card_univ,Fintype.card_fin,Fin.card_filter_val_lt,min_eq_right (Nat.sub_le _ _),
    nsmul_eq_mul,mul_one]
  omega

theorem dither_mean (hQ : 0 < Q) (x : ℤ) :
    ∑ t : Fin Q, (1/(Q:ℝ))*((x:ℝ)-Q*(dither Q x t:ℝ)) = 0 := by
  rw [← mul_sum,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Int.cast_sum,dither_sum hQ,sub_self,mul_zero]

end Tight.Fair
#print axioms Tight.Fair.dither_mono
#print axioms Tight.Fair.dither_mono_t
#print axioms Tight.Fair.dither_error_real
#print axioms Tight.Fair.dither_neg
#print axioms Tight.Fair.dither_sum
#print axioms Tight.Fair.dither_mean
