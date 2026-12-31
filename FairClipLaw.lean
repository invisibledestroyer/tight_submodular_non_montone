import FairClip
import FairLayer

namespace Tight.Fair
open Finset Tight.DetRound Tight.Compare
variable {I J T Ω : Type} [DecidableEq I] [Fintype I] [Fintype J] [Fintype Ω]
    (L : ℕ) (A : (J → ℤ) → T → Finset I)
    {μ : Ω → ℝ} {V : Ω → (J → ℤ) × T × Bool}

omit [DecidableEq I] in
theorem clip_assoc [Preorder T] (hA : Monotone (fun p : (J → ℤ) × T => A p.1 p.2))
    (hv : AssociatedAt μ V) :
    Associated μ (fun w => clip L A (V w)) :=
  hv.map (clip_mono L A hA)

theorem complement_mean {Z : Ω → Finset I} (htotal : ∑ w, μ w = 1)
    (e : Ω ≃ Ω) (hm : ∀ w, μ (e w) = μ w) (hz : ∀ w, Z (e w) = (Z w)ᶜ) (i : I) :
    marginal μ Z i = 1/2 := by
  let h := fun w => if i ∈ Z w then μ w else 0
  have hp (w : Ω) : h (e w) + h w = μ w := by
    by_cases hi : i ∈ Z w <;> simp [h,hz,hm,hi]
  have hh := sum_congr (s₁ := univ) rfl (fun w _ => hp w)
  rw [sum_add_distrib,e.sum_comp h,htotal] at hh
  change (∑ w, h w) = 1/2
  linarith only [hh]

theorem clip_mean (r : T → T) (ha : ∀ y t, A (-y) (r t) = (A y t)ᶜ)
    (htotal : ∑ w, μ w = 1) (e : Ω ≃ Ω) (hm : ∀ w, μ (e w) = μ w)
    (hv : ∀ w, V (e w) = clipFlip r (V w)) (i : I) :
    marginal μ (fun w => clip L A (V w)) i = 1/2 := by
  apply complement_mean htotal e hm _ i
  intro w
  rw [hv,clip_flip L A r ha]

omit [DecidableEq I] [Fintype I] in
/-- Association and symmetry can also be read directly from an equality
of finite integrals. This lets one drop a redundant representation of
the sampler after proving the inequalities on its uncompressed law. -/
theorem assoc_of_law {Γ : Type} [Fintype Γ] {ν : Γ → ℝ} {Z : Ω → Finset I}
    {W : Γ → Finset I} (ha : Associated μ Z)
    (he : ∀ f : Finset I → ℝ, (∑ o, ν o * f (W o)) = ∑ o, μ o * f (Z o)) :
    Associated ν W := by
  intro a b h₁ h₂
  rw [he (fun S => a S*b S),he a,he b]
  exact ha a b h₁ h₂

omit [Fintype I] in
theorem marginal_of_law {Γ : Type} [Fintype Γ] {ν : Γ → ℝ} {Z : Ω → Finset I}
    {W : Γ → Finset I}
    (he : ∀ f : Finset I → ℝ, (∑ o, ν o * f (W o)) = ∑ o, μ o * f (Z o)) (i : I) :
    marginal ν W i = marginal μ Z i := by
  simpa only [marginal,mul_ite,mul_one,mul_zero] using
    he (fun S => if i ∈ S then 1 else 0)

end Tight.Fair
#print axioms Tight.Fair.clip_assoc
#print axioms Tight.Fair.clip_mean
#print axioms Tight.Fair.assoc_of_law
#print axioms Tight.Fair.marginal_of_law
