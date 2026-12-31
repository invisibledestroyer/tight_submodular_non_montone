import FairChord
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Integrate the fair chord under a random common bias, including
continuous mixtures. The normal comparison itself is a separate step. -/
namespace Tight.Fair
open Finset Sampling Compare MeasureTheory
variable {I Ω : Type} [DecidableEq I] [Fintype I] [MeasurableSpace Ω]
    {l : List I} {f : Finset I → ℝ} {p : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Fintype I] in
lemma measurable_common (hp : Measurable p) (l : List I) (f : Finset I → ℝ) :
    Measurable (fun o => draw l (fun _ => p o) f) := by
  induction l generalizing f with
  | nil => exact measurable_const
  | cons i l ih =>
    have he (o) : draw (i :: l) (fun _ => p o) f =
        (1-p o)*draw l (fun _ => p o) f +
        p o*draw l (fun _ => p o) (fun S => f (insert i S)) := by
      rw [draw]
      exact draw_linear (f := f) (g := fun S => f (insert i S)) _ _
    simp_rw [he]
    exact ((measurable_const.sub hp).mul (ih f)).add
      (hp.mul (ih (fun S => f (insert i S))))

lemma integrable_common (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hm : Measurable p) (hp : ∀ᵐ o ∂μ, 0 ≤ p o ∧ p o ≤ 1) :
    Integrable (fun o => draw l (fun _ => p o) f) μ := by
  refine (integrable_const (4 * draw l (fun _ => 1/2) f)).mono'
    (measurable_common hm l f).aestronglyMeasurable ?_
  apply hp.mono
  intro o ho
  dsimp only
  rw [Real.norm_eq_abs,abs_of_nonneg (draw_nonneg hn (fun _ => ho))]
  exact (draw_mono (l := l) (fun _ => ho) (point_le_four hl hf hn)).trans_eq (draw_const _)

theorem integral_chord (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hm : Measurable p) (hp : ∀ᵐ o ∂μ, 0 ≤ p o ∧ p o ≤ 1)
    {d : ℝ} (hd : (∫ o, |p o - 1/2| ∂μ) ≤ d) :
    (1 - 2*d) * draw l (fun _ => 1/2) f ≤ ∫ o, draw l (fun _ => p o) f ∂μ := by
  have ha : Integrable (fun o => |p o - 1/2|) μ := by
    refine (integrable_const (1/2 : ℝ)).mono'
      (continuous_abs.measurable.comp (hm.sub measurable_const)).aestronglyMeasurable ?_
    apply hp.mono
    intro o ho
    dsimp only
    rw [Real.norm_eq_abs,abs_abs]
    exact abs_le.mpr (by constructor <;> linarith only [ho.1,ho.2])
  let U := draw l (fun _ => 1/2) f
  have hb := ((integrable_const (1:ℝ)).sub (ha.const_mul 2)).mul_const U
  have hc := integral_mono_ae hb (integrable_common hl hf hn hm hp)
    (hp.mono (fun _ ho => chord hl hf hn ho))
  simp only [Pi.sub_apply] at hc
  rw [integral_mul_const,integral_sub (integrable_const _) (ha.const_mul _),
      integral_const_mul,integral_const,probReal_univ,one_smul] at hc
  exact (mul_le_mul_of_nonneg_right (by linarith only [hd]) (draw_nonneg hn half_prob)).trans hc

/-- Conversion of the additive losses in §5.1 to a relative fair-law loss. -/
theorem losses (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    {δ G Y T V : ℝ} (hδ : 0 ≤ δ)
    (hg : (1 - 8*δ) * draw l (fun _ => 1/2) f ≤ G)
    (hy : G - δ * univ.sup' univ_nonempty f ≤ Y)
    (ht : Y - δ * univ.sup' univ_nonempty f ≤ T)
    (hv : T - 2*δ * univ.sup' univ_nonempty f ≤ V) :
    (1 - 24*δ) * draw l (fun _ => 1/2) f ≤ V := by
  linarith only [hg,hy,ht,hv,mul_le_mul_of_nonneg_left (max_le_four hl hf hn) hδ]

end Tight.Fair
#print axioms Tight.Fair.integrable_common
#print axioms Tight.Fair.integral_chord
#print axioms Tight.Fair.losses
