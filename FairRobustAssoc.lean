import FairRobustBounds

namespace Tight.Fair
open Finset Tight.DetRound Robust
variable {I Ω : Type} [Fintype I] [Fintype Ω]
    {μ : Ω → ℝ} {Z : Ω → Finset I} {q : Ω → ℚ} {β : ℝ}
    (hm : ∀ o, 0 ≤ μ o) (ht : ∑ o, μ o = 1) (ha : Associated μ Z)
    (hb : 0 < β) (hb' : β < 1) (hq : ∀ o, 0 ≤ q o)
    (hu : ∀ o, (q o:ℝ) ≤ (1-β)*μ o)
    (he : ∑ o, ((1-β)*μ o - (q o:ℝ)) ≤ β^2/16)

include hm ht ha hb hb' hq hu he

/-- The product of these shifted observables vanishes at both endpoints.
Reducing interior masses can only reduce its expectation. -/
theorem robust_shifted (f g : Finset I → ℝ) (hf : Monotone f) (hg : Antitone g)
    (hf₀ : f ∅ = 0) (hg₀ : g univ = 0) :
    (∑ w, (robustMass q w:ℝ) * (f (robustSet Z w) * g (robustSet Z w))) ≤
      (∑ w, (robustMass q w:ℝ) * f (robustSet Z w)) *
      (∑ w, (robustMass q w:ℝ) * g (robustSet Z w)) := by
  have hF (S : Finset I) : 0 ≤ f S ∧ f S ≤ f univ :=
    ⟨hf₀.ge.trans (hf (empty_subset S)),hf (subset_univ _)⟩
  have hG (S : Finset I) : 0 ≤ g S ∧ g S ≤ g ∅ :=
    ⟨hg₀.ge.trans (hg (subset_univ S)),hg (empty_subset _)⟩
  have h₁ := mean_range hm ht (f := fun o => f (Z o)) (fun o => hF (Z o))
  have h₂ := mean_range hm ht (f := fun o => g (Z o)) (fun o => hG (Z o))
  let e := ∑ o, ((1-β)*μ o - (q o:ℝ))
  have he₀ : 0 ≤ e := sum_nonneg fun o _ => sub_nonneg.mpr (hu o)
  have he₁ : 0 ≤ β-e := by
    change e ≤ β^2/16 at he
    linarith only [hb,he,mul_le_of_le_one_right hb.le hb'.le]
  have hscale := sub_nonneg.mpr hb'.le
  have hqsum : (∑ o, (q o:ℝ)) ≤ 1 := by
    have h := sum_le_sum (s := univ) (fun o _ => hu o)
    rw [← mul_sum,ht,mul_one] at h
    exact h.trans (sub_le_self _ hb.le)
  have hl := mean_lower hu ht (f := fun o => f (Z o)) (fun o => (hF (Z o)).2)
  have hr := mean_lower hu ht (f := fun o => g (Z o)) (fun o => (hG (Z o)).2)
  rw [robust_sum q Z (fun S => f S*g S),robust_sum q Z f,robust_sum q Z g]
  simp only [hf₀,hg₀,zero_mul,mul_zero,add_zero,zero_add]
  calc
    _ ≤ (1-β)*(∑ o, μ o*(f (Z o)*g (Z o))) := by
      rw [mul_sum]
      apply sum_le_sum
      intro o _
      rw [← mul_assoc (1-β)]
      exact mul_le_mul_of_nonneg_right (hu o) (mul_nonneg (hF _).1 (hG _).1)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (ha f g hf hg) hscale).trans
      ((shifted_product hb hb' he₀ he h₁ h₂).trans
        (mul_le_mul hl hr
          (add_nonneg (mul_nonneg hscale h₂.1) (div_nonneg
            (mul_nonneg he₁ (hG ∅).1) (by norm_num)))
          (add_nonneg (sum_nonneg fun o _ => mul_nonneg (by exact_mod_cast hq o)
            (hF (Z o)).1) (mul_nonneg (div_nonneg (sub_nonneg.mpr hqsum)
            (by norm_num)) (hF univ).1))))

theorem robust_assoc : Associated (fun w => (robustMass q w:ℝ)) (robustSet Z) := by
  intro f g hf hg
  have htotal : ∑ w, (robustMass q w:ℝ) = 1 := by exact_mod_cast robustMass_total q
  apply unshift htotal (fun w => f (robustSet Z w)) (fun w => g (robustSet Z w))
    (f ∅) (g univ)
  exact robust_shifted hm ht ha hb hb' hq hu he
    (fun S => f S - f ∅) (fun S => g S - g univ)
    (fun _ _ h => sub_le_sub (hf h) le_rfl) (fun _ _ h => sub_le_sub (hg h) le_rfl)
    (sub_self _) (sub_self _)

end Tight.Fair
#print axioms Tight.Fair.robust_shifted
#print axioms Tight.Fair.robust_assoc
