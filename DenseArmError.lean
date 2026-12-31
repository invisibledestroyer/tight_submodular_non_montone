import DenseArmSecant
import DenseArmScale

/-! Both slope rows with the actual step and slack in (6.2). -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Tight.Compare Tight.DenseArm Tight.Sampling
variable {I : Type} [DecidableEq I] (s : Stage) {V Y : ℝ}
    {U : Finset I} {P : (I → ℝ) → ℝ} {v : I → ℝ} {k : Finset I → ℝ}
    {l : List I}

abbrev armReady (P : (I → ℝ) → ℝ) (v : I → ℝ) (k : Finset I → ℝ)
    (l : List I) (V : ℝ) :=
  Base P v k l (s.g.Kpass*V) s.a s.g.h s.γ s.q (s.ζ*(s.g.Kpass*V))

theorem arm_ready (plane : LineSupport P)
    (bound : ∀ x, ProbVec x → 0 ≤ P x ∧ P x ≤ (s.g.Kpass:ℝ)*V) (prob : ProbVec v)
    (inside : Interior v l.toFinset s.a) (sub : Submodular k) (unique : l.Nodup)
    (near : ∀ A ⊆ l.toFinset, |k A - P (bump v A ((s.q:ℝ)*s.γ))| ≤
        s.ζ*((s.g.Kpass:ℝ)*V)) : s.armReady P v k l V :=
  ⟨plane,bound,prob,inside,by exact_mod_cast s.a_range.1,by exact_mod_cast s.γ_pos,
    by exact_mod_cast (show s.γ ≤ s.a by linarith only [s.a_range.1,s.γ_a]),s.γ_h,
    by exact_mod_cast s.q_range.1,by exact_mod_cast s.q_range.2.le,sub,unique,near⟩

lemma arm_cost (hV : 0 ≤ V) :
    2*(s.ζ*((s.g.Kpass:ℝ)*V))/s.γ +
    2*(s.γ*((s.g.Kpass:ℝ)*V)/s.a)/s.g.h +
    2*(s.ζ*((s.g.Kpass:ℝ)*V))/s.g.h ≤ (s.g.kpass s.η:ℝ)*V := by
  apply le_trans _ (mul_le_mul_of_nonneg_right s.arm_error hV)
  apply le_of_eq
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem arm_upper (b : s.armReady P v k l V) (hV : 0 ≤ V) (hu : U ⊆ l.toFinset)
    (hb : ProbVec (bump v U (-((s.q:ℝ)*s.g.h))))
    (ht : |Y - P (bump v U (-((s.q:ℝ)*s.g.h)))| ≤ s.ζ*((s.g.Kpass:ℝ)*V)) :
    (∑ i ∈ U, scaled k (s.γ:ℝ) l i) ≤ (k ∅ - Y)/s.g.h + (s.g.kpass s.η:ℝ)*V := by
  have hK : (0:ℝ) < s.g.Kpass := by exact_mod_cast s.g.Kpass_pos
  have he := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (div_nonneg
    (mul_nonneg b.step.le (mul_nonneg hK.le hV)) b.pos.le)) s.g.h_pos.le
  linarith only [b.upper hu hb ht,he,s.arm_cost hV]

theorem arm_lower (b : s.armReady P v k l V) (hV : 0 ≤ V) (hu : U ⊆ l.toFinset)
    (hb : ProbVec (bump v U ((s.q:ℝ)*s.g.h)))
    (ht : |Y - P (bump v U ((s.q:ℝ)*s.g.h))| ≤ s.ζ*((s.g.Kpass:ℝ)*V)) :
    (Y - k ∅)/s.g.h ≤ (∑ i ∈ U, scaled k (s.γ:ℝ) l i) + (s.g.kpass s.η:ℝ)*V := by
  linarith only [b.lower hu hb ht,s.arm_cost hV]

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.arm_upper
#print axioms Tight.FiniteLP.Stage.arm_lower
