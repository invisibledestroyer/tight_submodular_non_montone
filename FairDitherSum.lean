import FairDither
import FairVariance
import FairScale

/-! Stochastic rounding of every latent coordinate. Each codeword
visits r distinct sites, so the root mean square error grows as √r. -/
noncomputable section
namespace Tight.Fair
open Finset Sampling Compare
variable {n r m Q H : ℕ}

def flat (Q : ℕ) (_ : Fin Q) := 1/(Q:ℝ)
lemma flat_nn (Q : ℕ) (t : Fin Q) : 0 ≤ flat Q t := by unfold flat; positivity
lemma flat_total (hQ : 0 < Q) : ∑ t, flat Q t = 1 := by
  simp [flat,show (Q:ℝ) ≠ 0 by positivity]

def coarse (Q : ℕ) (z : Axis r m → ℤ) (v : Axis r m → Fin Q) :=
  fun j => dither Q (z j) (v j)

theorem inner_error (hQ : 0 < Q) (z : Axis r m → ℤ) (c : CodeWord r m) :
    (∑ v, iidMass (flat Q) v *
      ((inner c z - (Q:ℤ)*inner c (coarse Q z v)).natAbs:ℝ)) ≤ Real.sqrt r * Q := by
  let b := fun j => (j,c j)
  have hb : Function.Injective b := fun _ _ h => congrArg Prod.fst h
  let e := fun j (x : Fin Q) => (z (b j):ℝ) - Q*(dither Q (z (b j)) x:ℝ)
  have h := iid_abs_sum (flat_nn Q) (flat_total hQ) b hb e
    (fun j => dither_mean hQ (z (b j))) (fun j => dither_error_real hQ (z (b j))) (Nat.cast_nonneg _)
  simpa only [Fintype.card_fin,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,inner,Int.cast_sum,coarse,e,b,sum_sub_distrib,← mul_sum] using h

def scores (c : Fin n → CodeWord r m) (z : Axis r m → ℤ) := fun i => inner (c i) z

theorem coarse_loss (hQ : 0 < Q) (hH : 0 < H) (c : Fin n → CodeWord r m) (z : Axis r m → ℤ)
    {f : Finset (Fin n) → ℝ} (hf : Submodular f) (hn : ∀ U, 0 ≤ f U) :
    cutAvg (Q*H) (scores c z) f -
      (4*Real.sqrt r/H)*draw (List.finRange n) (fun _ => 1/2) f ≤
        ∑ v, iidMass (flat Q) v * cutAvg H (scores c (coarse Q z v)) f := by
  have hl : Full (List.finRange n) := ⟨List.nodup_finRange _,fun i => List.mem_finRange i⟩
  have h := cut_loss_relative hl (Nat.mul_pos hQ hH) hf hn (iid_nn (flat_nn Q))
    (iid_total (flat_total hQ)) (show 0 ≤ Real.sqrt r * (Q:ℝ) by positivity) (scores c z)
    (fun v i => (Q:ℤ)*scores c (coarse Q z v) i) (fun i => inner_error hQ z (c i))
  have he : (4*(Real.sqrt r * (Q:ℝ))/((Q*H:ℕ):ℝ)) = 4*Real.sqrt r/H := by
    rw [Nat.cast_mul]
    field_simp
  simp only [cut_scale hH hQ,he] at h
  exact h

end Tight.Fair
#print axioms Tight.Fair.inner_error
#print axioms Tight.Fair.coarse_loss
