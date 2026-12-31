import FairPerturb
import Mathlib.Logic.Equiv.Fin.Basic

/-! Scaling integer scores and threshold radius by the same positive
integer repeats each threshold exactly that many times. -/
namespace Tight.Fair
open Finset
variable {I : Type} [Fintype I] {H Q : ℕ}

def scaleIndex (H Q : ℕ) : Fin (2*H) × Fin Q ≃ Fin (2*(Q*H)) :=
  finProdFinEquiv.trans (finCongr (by ring))

lemma cut_block (hQ : 0 < Q) (u : I → ℤ) (t : Fin (2*H)) (r : Fin Q) :
    cut (Q*H) (fun i => (Q:ℤ)*u i) (scaleIndex H Q (t,r)) = cut H u t := by
  have hr : (r.val:ℤ) < Q := by exact_mod_cast r.isLt
  have hp : 0 ≤ (Q:ℤ) := by positivity
  ext i
  simp only [cut,mem_filter,mem_univ,true_and]
  change ((Q*H:ℕ):ℤ) ≤ (Q:ℤ)*u i + ((r.val+Q*t.val:ℕ):ℤ) ↔ _
  push_cast
  constructor
  · intro h
    by_contra hn
    have hh : u i + (t.val:ℤ) + 1 ≤ H := by omega
    linarith only [h,hr,mul_le_mul_of_nonneg_left hh hp]
  intro h
  linarith only [Int.natCast_nonneg r.val,mul_le_mul_of_nonneg_left h hp]

theorem cut_scale (hH : 0 < H) (hQ : 0 < Q) (u : I → ℤ) (f : Finset I → ℝ) :
    cutAvg (Q*H) (fun i => (Q:ℤ)*u i) f = cutAvg H u f := by
  have he : (Q:ℝ) * Noise.rate (Q*H) = Noise.rate H := by
    unfold Noise.rate
    rw [Nat.cast_mul]
    field_simp
  rw [cutAvg,cutAvg,← (scaleIndex H Q).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  simp only [cut_block hQ,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,he]

end Tight.Fair
#print axioms Tight.Fair.cut_block
#print axioms Tight.Fair.cut_scale
