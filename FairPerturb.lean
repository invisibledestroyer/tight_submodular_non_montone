import FairNested
import FairCDF
import FairChord

/-! A simultaneous random perturbation may depend arbitrarily on the input
score vector. We average the common threshold *after* the perturbation.
The estimate uses the largest mean coordinate error, not their sum. -/
noncomputable section
namespace Tight.Fair
open Finset Compare Sampling
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] {H : ℕ}
    {p : Ω → ℝ} {f : Finset I → ℝ} {ε M : ℝ}

def cutAvg (H : ℕ) (u : I → ℤ) (f : Finset I → ℝ) :=
  ∑ t, Noise.rate H * f (cut H u t)

set_option maxHeartbeats 1200000 in
theorem cut_loss (hH : 0 < H) (hf : Submodular f) (hn : ∀ S, 0 ≤ f S) (hb : ∀ S, f S ≤ M)
    (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1) (he : 0 ≤ ε)
    (u : I → ℤ) (v : Ω → I → ℤ)
    (hm : ∀ i, ∑ w, p w * ((u i - v w i).natAbs:ℝ) ≤ ε) :
    cutAvg H u f - M*ε/H ≤ ∑ w, p w * cutAvg H (v w) f := by
  let q := fun w : Ω × Fin (2*H) => p w.1 * Noise.rate H
  have hr : 0 ≤ Noise.rate H := by unfold Noise.rate; positivity
  have hq : ∑ w, q w = 1 := by
    simp only [q,Fintype.sum_prod_type,← mul_sum,Noise.rate_total hH,mul_one,ht]
  have h := nested_loss (μ := fun _ : Fin (2*H) => Noise.rate H) (ν := q)
    (fun i => (u i:ℝ)) hf hn hb (Noise.rate_total hH)
    hq (fun w => mul_nonneg (hp _) hr) (Z := cut H u)
    (Y := fun w => cut H (v w.1) w.2)
    (fun t => ⟨_,cut_eq H u t⟩) (mul_nonneg hr he)
    (fun i => (cut_lip_mix hH hp ht u v i).trans (mul_le_mul_of_nonneg_left (hm i) hr))
  have hL : 2*M*(Noise.rate H*ε) = M*ε/H := by unfold Noise.rate; field_simp
  rw [hL] at h
  simpa only [q,cutAvg,Fintype.sum_prod_type,mul_assoc,mul_sum] using h

theorem cut_loss_relative {l : List I} (hl : Full l) (hH : 0 < H)
    (hf : Submodular f) (hn : ∀ S, 0 ≤ f S)
    (hp : ∀ w, 0 ≤ p w) (ht : ∑ w, p w = 1) (he : 0 ≤ ε)
    (u : I → ℤ) (v : Ω → I → ℤ)
    (hm : ∀ i, ∑ w, p w * ((u i - v w i).natAbs:ℝ) ≤ ε) :
    cutAvg H u f - (4*ε/H)*draw l (fun _ => 1/2) f ≤ ∑ w, p w * cutAvg H (v w) f := by
  refine le_trans (le_of_eq ?_) (cut_loss hH hf hn (point_le_four hl hf hn) hp ht he u v hm)
  ring

end Tight.Fair
#print axioms Tight.Fair.cut_loss
#print axioms Tight.Fair.cut_loss_relative
