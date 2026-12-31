import FairNoiseLaw

/-! The uniform integer threshold has a clipped affine CDF. Moving a
coordinate by one can change at most one of its threshold outcomes. -/
namespace Tight.Fair
open Finset Compare
variable {I Ω : Type} [Fintype I] [DecidableEq I] {H : ℕ}

def cut (H : ℕ) (u : I → ℤ) (t : Fin (2*H)) : Finset I :=
  univ.filter fun i => (H:ℤ) ≤ u i + t.val

theorem cut_eq (H : ℕ) (u : I → ℤ) (t : Fin (2*H)) :
    cut H u t = univ.filter (fun i => (H:ℝ) - t.val ≤ (u i:ℝ)) := by
  ext i
  simp only [cut,mem_filter,mem_univ,true_and,sub_le_iff_le_add]
  exact_mod_cast Iff.rfl

def cutCount (H : ℕ) (z : ℤ) := 2*H - min (2*H) ((H:ℤ)-z).toNat

lemma cut_marginal (H : ℕ) (u : I → ℤ) (i : I) :
    marginal (fun _ => Noise.rate H) (cut H u) i = Noise.rate H * cutCount H (u i) := by
  have he : (univ.filter fun t : Fin (2*H) => i ∈ cut H u t) =
      (univ.filter fun t : Fin (2*H) => t.val < ((H:ℤ)-u i).toNat)ᶜ := by
    ext t
    simp only [cut,mem_filter,mem_univ,true_and,mem_compl]
    omega
  rw [marginal,← sum_filter,he,sum_const,card_compl,Fintype.card_fin,
    Fin.card_filter_val_lt,nsmul_eq_mul,mul_comm]
  rfl

lemma cutCount_lip (H : ℕ) (x y : ℤ) :
    |(cutCount H x:ℝ) - cutCount H y| ≤ ((x-y).natAbs:ℝ) := by
  have h : ((cutCount H x:ℤ) - cutCount H y).natAbs ≤ (x-y).natAbs := by
    unfold cutCount
    omega
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  rwa [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at h'

theorem cut_lip (hH : 0 < H) (u v : I → ℤ) (i : I) :
    |marginal (fun _ => Noise.rate H) (cut H u) i -
      marginal (fun _ => Noise.rate H) (cut H v) i| ≤
    Noise.rate H * ((u i-v i).natAbs:ℝ) := by
  have hr : 0 < Noise.rate H := by unfold Noise.rate; positivity
  rw [cut_marginal,cut_marginal,← mul_sub,abs_mul,abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left (cutCount_lip _ _ _) hr.le

variable [Fintype Ω] {p : Ω → ℝ}

theorem cut_lip_mean (hH : 0 < H) (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1)
    (u : I → ℤ) (v : Ω → I → ℤ) (i : I) :
    |marginal (fun _ => Noise.rate H) (cut H u) i -
      ∑ w, p w * marginal (fun _ => Noise.rate H) (cut H (v w)) i| ≤
    Noise.rate H * ∑ w, p w * ((u i-v w i).natAbs:ℝ) := by
  let a := marginal (fun _ => Noise.rate H) (cut H u) i
  let b := fun w => marginal (fun _ => Noise.rate H) (cut H (v w)) i
  have he : a - (∑ w, p w * b w) = ∑ w, p w * (a-b w) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,ht,one_mul]
  rw [he,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro w _
  rw [abs_mul,abs_of_nonneg (hp w),mul_left_comm (Noise.rate H)]
  exact mul_le_mul_of_nonneg_left (cut_lip hH u (v w) i) (hp w)

theorem cut_lip_mix (hH : 0 < H) (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1)
    (u : I → ℤ) (v : Ω → I → ℤ) (i : I) :
    |marginal (fun _ => Noise.rate H) (cut H u) i -
      marginal (fun w : Ω × Fin (2*H) => p w.1 * Noise.rate H)
        (fun w => cut H (v w.1) w.2) i| ≤
    Noise.rate H * ∑ w, p w * ((u i-v w i).natAbs:ℝ) := by
  simpa only [marginal,Fintype.sum_prod_type,mul_sum,mul_ite,mul_zero]
    using cut_lip_mean hH hp ht u v i

end Tight.Fair
#print axioms Tight.Fair.cut_eq
#print axioms Tight.Fair.cut_lip
#print axioms Tight.Fair.cut_lip_mean
#print axioms Tight.Fair.cut_lip_mix
