import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! One smooth primitive supplies both the clipped sparse parameter and
the exact matching function of §9.2. -/
noncomputable section
namespace Tight.Saturation
open Real
open scoped ContDiff

def hinge (x : ℝ) := ∫ t in (0:ℝ)..x, smoothTransition t

lemma hinge_deriv (x : ℝ) : HasDerivAt hinge (smoothTransition x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (smoothTransition.continuous.intervalIntegrable _ _)
    smoothTransition.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    smoothTransition.continuousAt

@[fun_prop] lemma hinge_smooth : ContDiff ℝ ∞ hinge := by
  rw [contDiff_infty_iff_deriv]
  have h : deriv hinge = smoothTransition := funext fun x => (hinge_deriv x).deriv
  exact ⟨fun x => (hinge_deriv x).differentiableAt,h.symm ▸ smoothTransition.contDiff⟩

lemma transition_reflect (x : ℝ) : smoothTransition x + smoothTransition (1-x) = 1 := by
  have hd := smoothTransition.pos_denom x
  unfold smoothTransition
  rw [sub_sub_cancel,add_comm (expNegInvGlue (1-x)),← add_div,div_self hd.ne']

lemma hinge_reflect (x : ℝ) : hinge x - hinge (1-x) = x - 1/2 := by
  let f : ℝ → ℝ := fun y => hinge y - hinge (1-y) - y
  have hf (y : ℝ) : HasDerivAt f 0 y := by
    have h := ((hinge_deriv y).sub ((hinge_deriv (1-y)).comp y
      ((hasDerivAt_id' y).const_sub 1))).sub (hasDerivAt_id' y)
    convert h using 1
    linarith only [transition_reflect y]
  have h := is_const_of_deriv_eq_zero (fun y => (hf y).differentiableAt)
    (fun y => (hf y).deriv) x (1/2)
  dsimp [f] at h
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at h
  linarith

lemma hinge_zero {x : ℝ} (hx : x ≤ 0) : hinge x = 0 := by
  unfold hinge
  refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
    intervalIntegral.integral_zero
  intro t ht
  rw [Set.uIcc_of_ge hx] at ht
  exact smoothTransition.zero_of_nonpos ht.2

lemma hinge_linear {x : ℝ} (hx : 1 ≤ x) : hinge x = x - 1/2 := by
  simpa only [hinge_zero (sub_nonpos.mpr hx),sub_zero] using hinge_reflect x

lemma hinge_mono : Monotone hinge := by
  refine monotone_of_deriv_nonneg (fun y => (hinge_deriv y).differentiableAt) ?_
  intro x
  rw [(hinge_deriv x).deriv]
  exact smoothTransition.nonneg _

lemma hinge_nn (x : ℝ) : 0 ≤ hinge x := by
  rcases le_total x 0 with h|h
  · exact (hinge_zero h).ge
  exact (hinge_zero le_rfl).ge.trans (hinge_mono h)

def join (κ s t : ℝ) := s + κ * hinge ((t-s)/κ + 1/2)

lemma join_symm {κ : ℝ} (hk : 0 < κ) (s t : ℝ) : join κ s t = join κ t s := by
  have h := hinge_reflect ((t-s)/κ + 1/2)
  rw [show 1-((t-s)/κ + 1/2) = (s-t)/κ + 1/2 by ring,add_sub_cancel_right] at h
  have e := (eq_div_iff hk.ne').mp h
  unfold join
  linarith only [e]

lemma join_ge {κ : ℝ} (hk : 0 < κ) (s t : ℝ) : s ≤ join κ s t ∧ t ≤ join κ s t := by
  have h (u v) : u ≤ join κ u v := le_add_of_nonneg_right (mul_nonneg hk.le (hinge_nn _))
  exact ⟨h s t,by rw [join_symm hk]; exact h t s⟩

lemma join_eq {κ s t : ℝ} (hk : 0 < κ) (h : s ≤ t - κ/2) : join κ s t = t := by
  rw [join_symm hk,join,hinge_zero]
  · ring
  rw [← le_sub_iff_add_le,div_le_iff₀ hk]
  linarith

lemma join_mono {κ s t s' t' : ℝ} (hk : 0 < κ) (hs : s ≤ s') (ht : t ≤ t') :
    join κ s t ≤ join κ s' t' := by
  have h (x : ℝ) {y z : ℝ} (hyz : y ≤ z) : join κ x y ≤ join κ x z :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (hinge_mono
      (add_le_add (div_le_div_of_nonneg_right (sub_le_sub_right hyz x) hk.le) le_rfl)) hk.le)
  exact (h s ht).trans (by rw [join_symm hk s,join_symm hk s']; exact h t' hs)

end Tight.Saturation
#print axioms Tight.Saturation.hinge_smooth
#print axioms Tight.Saturation.join_eq
#print axioms Tight.Saturation.join_mono
