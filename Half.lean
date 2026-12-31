import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit two-coordinate hidden oracle for a half-capacity block

The correction is half the squared distance to [-ζ, ζ]. The projection
inequality gives both a lower supporting affine function and a quadratic
upper estimate. Weighted endpoint sums then bound every mixed difference.
-/
namespace Tight.Half

noncomputable def J0 (w : ℝ) : ℝ := 2*w*(1-w)
noncomputable def H (ζ t : ℝ) : ℝ := (max 0 (|t|-ζ))^2 / 2
noncomputable def J (ζ u v : ℝ) : ℝ := J0 ((u+v)/2) + H ζ (u-v)

theorem J0_bounds {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    0 ≤ J0 w ∧ J0 w ≤ 1/2 := by
  unfold J0
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) hw) (sub_nonneg.mpr hw')
  · nlinarith [sq_nonneg (w-1/2)]

theorem J_bounds {ζ u v : ℝ} (hz : 0 < ζ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) : 0 ≤ J ζ u v ∧ J ζ u v ≤ 1 := by
  have h := J0_bounds (w := (u+v)/2) (by linarith) (by linarith)
  have ha : |u-v| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hmul : (max 0 (|u-v|-ζ))^2 ≤ (1:ℝ)^2 :=
    pow_le_pow_left₀ (le_max_left _ _) (max_le (by norm_num) (by linarith)) _
  unfold J H
  constructor
  · exact add_nonneg h.1 (div_nonneg (sq_nonneg _) (by norm_num))
  · linarith [h.2]

theorem J_corner {ζ : ℝ} (hz' : ζ < 1) :
    J ζ 1 0 = 1/2 + (1-ζ)^2/2 := by
  unfold J J0 H
  rw [sub_zero, abs_one, max_eq_right (sub_nonneg.mpr hz'.le)]
  ring

theorem J_agree {ζ u v : ℝ} (h : |u-v| < ζ) :
    J ζ u v = J0 ((u+v)/2) := by
  simp [J, H, max_eq_left (sub_nonpos.mpr h.le)]

private noncomputable def clip (ζ t : ℝ) : ℝ := max (-ζ) (min ζ t)

private theorem clip_range {ζ : ℝ} (hz : 0 < ζ) (t : ℝ) :
    -ζ ≤ clip ζ t ∧ clip ζ t ≤ ζ :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_opt {ζ t x : ℝ} (hx : -ζ ≤ x ∧ x ≤ ζ) :
    (t - clip ζ t) * (x - clip ζ t) ≤ 0 := by
  unfold clip
  rcases le_total t ζ with h | h
  · rw [min_eq_right h]
    rcases le_total t (-ζ) with ht | ht
    · rw [max_eq_left ht]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hx.1)
    · rw [max_eq_right ht, sub_self, zero_mul]
  · rw [min_eq_left h, max_eq_right (hx.1.trans hx.2)]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr hx.2)

private theorem H_eq {ζ : ℝ} (hz : 0 < ζ) (t : ℝ) :
    H ζ t = (t - clip ζ t)^2 / 2 := by
  unfold H clip
  rcases le_total t (-ζ) with h | h
  · rw [abs_of_nonpos (by linarith : t ≤ 0), min_eq_right (by linarith : t ≤ ζ),
      max_eq_left h, max_eq_right (by linarith : 0 ≤ -t-ζ)]
    ring
  rcases le_total t ζ with ht | ht
  · rw [min_eq_right ht, max_eq_right h, sub_self,
      max_eq_left (sub_nonpos.mpr (abs_le.mpr ⟨h,ht⟩))]
  · rw [abs_of_nonneg (by linarith : 0 ≤ t), min_eq_left ht,
      max_eq_right (by linarith : -ζ ≤ ζ), max_eq_right (sub_nonneg.mpr ht)]

private theorem H_remainder {ζ : ℝ} (hz : 0 < ζ) (s t : ℝ) :
    0 ≤ H ζ s - H ζ t - (t-clip ζ t)*(s-t) ∧
    H ζ s - H ζ t - (t-clip ζ t)*(s-t) ≤ (s-t)^2/2 := by
  rw [H_eq hz s, H_eq hz t]
  constructor
  · linarith only [clip_opt (t := t) (clip_range hz s),
      sq_nonneg ((s-clip ζ s)-(t-clip ζ t))]
  · linarith only [clip_opt (t := s) (clip_range hz t), sq_nonneg (clip ζ s - clip ζ t)]

private theorem H_mixed_nonneg {ζ : ℝ} (hz : 0 < ζ) (x a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ H ζ (x+a+b) - H ζ (x+a) - H ζ (x+b) + H ζ x ∧
    H ζ (x+a+b) - H ζ (x+a) - H ζ (x+b) + H ζ x ≤ a*b := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h | h
  · have he : a = 0 := by linarith
    simp [he]
  obtain ⟨h₁,h₁'⟩ := H_remainder hz x (x+a)
  obtain ⟨h₂,h₂'⟩ := H_remainder hz (x+a+b) (x+a)
  obtain ⟨h₃,h₃'⟩ := H_remainder hz x (x+b)
  obtain ⟨h₄,h₄'⟩ := H_remainder hz (x+a+b) (x+b)
  constructor
  · apply (mul_le_mul_iff_right₀ h).mp
    linarith only [mul_nonneg hb h₁, mul_nonneg ha h₂, mul_nonneg ha h₃,
      mul_nonneg hb h₄]
  · apply (mul_le_mul_iff_right₀ h).mp
    linarith only [mul_le_mul_of_nonneg_left h₁' hb, mul_le_mul_of_nonneg_left h₂' ha,
      mul_le_mul_of_nonneg_left h₃' ha, mul_le_mul_of_nonneg_left h₄' hb]

private theorem H_mixed {ζ : ℝ} (hz : 0 < ζ) (x a b : ℝ) :
    H ζ (x+a+b) - H ζ (x+a) - H ζ (x+b) + H ζ x ≤ |a| * |b| := by
  have h₀ := mul_nonneg (abs_nonneg a) (abs_nonneg b)
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    exact (H_mixed_nonneg hz x a b ha hb).2
  · have h := (H_mixed_nonneg hz (x+b) a (-b) ha (neg_nonneg.mpr hb)).1
    rw [show x+b+a+ -b = x+a by ring, show x+b+a = x+a+b by ring,
      show x+b+ -b = x by ring] at h
    linarith only [h, h₀]
  · have h := (H_mixed_nonneg hz (x+a) (-a) b (neg_nonneg.mpr ha) hb).1
    rw [show x+a+ -a = x by ring] at h
    linarith only [h, h₀]
  · have h := (H_mixed_nonneg hz (x+a+b) (-a) (-b) (neg_nonneg.mpr ha)
      (neg_nonneg.mpr hb)).2
    rw [show x+a+b+ -a = x+b by ring, show x+b+ -b = x by ring,
      show x+a+b+ -b = x+a by ring] at h
    rw [abs_of_nonpos ha, abs_of_nonpos hb]
    linarith only [h]

theorem J0_DR {w w' h : ℝ} (hw : w ≤ w') (hh : 0 ≤ h) :
    J0 (w'+h) - J0 w' ≤ J0 (w+h) - J0 w := by
  unfold J0
  linarith only [mul_nonneg (sub_nonneg.mpr hw) hh]

/-- Simultaneous increments are allowed, with no restriction on the base points. -/
theorem J_DR {ζ u v u' v' h k : ℝ} (hz : 0 < ζ) (hu : u ≤ u') (hv : v ≤ v')
    (hh : 0 ≤ h) (hk : 0 ≤ k) :
    J ζ (u'+h) (v'+k) - J ζ u' v' ≤ J ζ (u+h) (v+k) - J ζ u v := by
  have hmix := H_mixed hz (u-v) ((u'-v')-(u-v)) (h-k)
  rw [show u-v+((u'-v')-(u-v)) = u'-v' by ring,
    show u'-v'+(h-k) = u'+h-(v'+k) by ring,
    show u-v+(h-k) = u+h-(v+k) by ring] at hmix
  have hx : |(u'-v')-(u-v)| ≤ (u'-u)+(v'-v) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy : |h-k| ≤ h+k := abs_le.mpr ⟨by linarith, by linarith⟩
  have he := hmix.trans (mul_le_mul hx hy (abs_nonneg _)
    (add_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)))
  unfold J J0
  linarith only [he]

theorem exists_band {c : ℝ} (hc : 1/2 < c) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 ∧ 1/2 < c * J ζ 1 0 := by
  have hc' : 0 < c := by linarith
  have hp : 0 < 2*c := by linarith
  let ζ := (c-1/2)/(2*c)
  have hζ : 0 < ζ := div_pos (sub_pos.mpr hc) hp
  have hζ' : ζ < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have he : ζ * (2*c) = c-1/2 := div_mul_cancel₀ _ hp.ne'
  refine ⟨ζ, hζ, hζ', ?_⟩
  rw [J_corner hζ']
  linarith only [hc, he, mul_nonneg hc'.le (sq_nonneg ζ)]

end Tight.Half
