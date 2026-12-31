import FairRecode
import FairDitherSum
import FairDitherAbs

/-! A single coarse law works for every code and every payoff. Its
absolute first moment shrinks by exactly the grid spacing. -/
noncomputable section
namespace Tight.Fair.Noise
open Finset Compare Sampling
variable {n r m Q H : ℕ} (a : Noise)

def jitter (Q : ℕ) (w : a.X × Fin Q) := a.p w.1 * flat Q w.2
def shrink (Q : ℕ) (w : a.X × Fin Q) := dither Q (a.val w.1) w.2

theorem recode_coarse (hQ : 0 < Q) :
    ∃ (b : Noise) (e : a.X × Fin Q → b.X),
      b.p = pushMass (a.jitter Q) e ∧ ∀ w, b.val (e w) = a.shrink Q w := by
  let σ : (a.X × Fin Q) ≃ (a.X × Fin Q) :=
    ⟨fun w => (w.1.rev,w.2.rev),fun w => (w.1.rev,w.2.rev),by intro; simp,by intro; simp⟩
  refine recode (p := a.jitter Q) (fun w => mul_nonneg (a.nn w.1) (flat_nn Q w.2)) ?_ (a.shrink Q) σ ?_ ?_
  · simp only [jitter,Fintype.sum_prod_type,← mul_sum,flat_total hQ,mul_one,a.total]
  · intro w
    simp only [σ,Equiv.coe_fn_mk,jitter,a.symm,flat]
  · intro w
    simp only [σ,Equiv.coe_fn_mk,shrink,a.val_rev,dither_neg hQ]

variable {a b : Noise} {e : a.X × Fin Q → b.X}
    (he : b.p = pushMass (a.jitter Q) e) (hv : ∀ w, b.val (e w) = a.shrink Q w)
include he hv

theorem moment_coarse (hQ : 0 < Q) : b.moment = a.moment/Q := by
  rw [moment,he,push_eval (a.jitter Q) e (fun x => ((b.val x).natAbs:ℝ))]
  rw [Fintype.sum_prod_type,moment,sum_div]
  refine sum_congr rfl fun x _ => ?_
  simp only [jitter,hv,shrink,flat,mul_assoc]
  rw [← mul_sum,dither_abs_mean hQ,← mul_div_assoc]

theorem test_coarse (hQ : 0 < Q) (hH : 0 < H) (c : Fin n → CodeWord r m)
    {f : Finset (Fin n) → ℝ} (hf : Submodular f) (hn : ∀ S, 0 ≤ f S) :
    a.test c (Q*H) f - (4*Real.sqrt r/H)*draw (List.finRange n) (fun _ => 1/2) f ≤
      b.test c H f := by
  let G (v : Axis r m → b.X) := cutAvg H (scores c (fun j => b.val (v j))) f
  let F (v : Axis r m → a.X × Fin Q) := G (fun j => e (v j))
  change _ ≤ ∑ v, iidMass b.p v * G v
  rw [he,iid_push (a.jitter Q) e G]
  change _ ≤ ∑ v, iidMass (fun w : a.X × Fin Q => a.p w.1 * flat Q w.2) v * F v
  rw [iid_pair a.p (flat Q) F]
  have h := sum_le_sum (s := univ) (fun v : Axis r m → a.X => fun _ =>
    mul_le_mul_of_nonneg_left (coarse_loss hQ hH c (fun j => a.val (v j)) hf hn) (iid_nn a.nn v))
  simp only [mul_sub,sum_sub_distrib,← sum_mul,iid_total a.total,one_mul] at h
  simp only [F,G,hv]
  exact h

end Tight.Fair.Noise
#print axioms Tight.Fair.Noise.recode_coarse
#print axioms Tight.Fair.Noise.moment_coarse
#print axioms Tight.Fair.Noise.test_coarse
