import GridKernel

/-! 第 8.2、8.3 节用到的核平移估计。允许有界的可测阶梯函数。 -/
noncomputable section
namespace Tight.Kernel
open MeasureTheory Set Metric Filter
open scoped ContDiff
variable {ι : Type} [Fintype ι] {K : Vec ι → ℝ}

def Regular (K : Vec ι → ℝ) : Prop :=
  Continuous K ∧ HasCompactSupport K ∧
  ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |K x - K y| ≤ L * ‖x-y‖

lemma regular (hc : HasCompactSupport K) (hs : ContDiff ℝ ∞ K) : Regular K := by
  have hd := (hs.fderiv_right (m := ∞) (by simp)).continuous
  have hdc : HasCompactSupport (fderiv ℝ K) := hc.fderiv ℝ
  obtain ⟨L,hL⟩ := (hdc.isCompact_range hd).isBounded.exists_norm_le
  have h (x : Vec ι) : ‖fderiv ℝ K x‖ ≤ L := hL _ (mem_range_self x)
  refine ⟨hs.continuous,hc,L,(norm_nonneg _).trans (h 0),fun x y => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (univ : Set (Vec ι))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hs.differentiable (by simp) z) (fun z _ => h z) (mem_univ y) (mem_univ x)

lemma Regular.abs (h : Regular K) : Regular (fun x => |K x|) := by
  obtain ⟨hc,hk,L,hp,hl⟩ := h
  exact ⟨hc.abs,hk.abs,L,hp,fun x y => (abs_abs_sub_abs_le _ _).trans (hl x y)⟩

lemma Regular.weighted (h : Regular K) {F : Vec ι → ℝ} {M : ℝ}
    (hf : Measurable F) (hb : ∀ x, |F x| ≤ M) : Integrable (fun x => K x * F x) := by
  have hi := h.1.integrable_of_hasCompactSupport h.2.1 (μ := volume)
  apply (hi.norm.mul_const M).mono' (h.1.measurable.mul hf).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    simp only [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

lemma Regular.shifted (h : Regular K) (s : Vec ι) : Regular (fun x => K (x-s)) := by
  obtain ⟨hc,hk,L,hp,hl⟩ := h
  refine ⟨hc.comp (continuous_id.sub continuous_const), ?_, L,hp, ?_⟩
  · obtain ⟨S,hS,hz⟩ := exists_compact_iff_hasCompactSupport.mpr hk
    refine exists_compact_iff_hasCompactSupport.mp
      ⟨(fun x => x+s) '' S, hS.image (continuous_id.add continuous_const), ?_⟩
    intro x hx
    exact hz _ (fun hh => hx ⟨x-s,hh,sub_add_cancel x s⟩)
  · intro x y
    simpa only [sub_sub_sub_cancel_right] using hl (x-s) (y-s)

lemma Regular.shift_bound (h : Regular K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Vec ι → ℝ) (M : ℝ), Measurable F → (∀ x, |F x| ≤ M) →
      ∀ s : Vec ι, ‖s‖ ≤ 1 →
      |(∫ x, K x * F (x+s)) - ∫ x, K x * F x| ≤ C * M * ‖s‖ := by
  obtain ⟨S,hS,hz⟩ := exists_compact_iff_hasCompactSupport.mpr h.2.1
  obtain ⟨R,hR⟩ := hS.isBounded.exists_norm_le
  obtain ⟨L,hp,hl⟩ := h.2.2
  let U := closedBall (0 : Vec ι) (R+1)
  have hu : IsCompact U := isCompact_closedBall _ _
  have hf : volume U ≠ ⊤ := hu.measure_lt_top.ne
  refine ⟨volume.real U * L, mul_nonneg measureReal_nonneg hp, ?_⟩
  intro F M hm hb s hs
  have he : (∫ x, K x * F (x+s)) = ∫ x, K (x-s) * F x := by
    simpa using (integral_add_right_eq_self (μ := volume) (fun x => K (x-s) * F x) s)
  rw [he,← integral_sub ((h.shifted s).weighted hm hb) (h.weighted hm hb)]
  let B := L * ‖s‖ * M
  have hi : Integrable (U.indicator (fun _ => B)) volume :=
    (integrable_indicator_iff hu.measurableSet).mpr (integrableOn_const hf)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun x => ?_)).trans_eq ?_
  · by_cases hx : x ∈ U
    · rw [indicator_of_mem hx,Real.norm_eq_abs,← sub_mul,abs_mul]
      have e := hl (x-s) x
      rw [sub_right_comm,sub_self,zero_sub,norm_neg] at e
      exact mul_le_mul e (hb x) (abs_nonneg _) (mul_nonneg hp (norm_nonneg _))
    have h₁ : x ∉ S := fun hn => hx (mem_closedBall_zero_iff.mpr
      ((hR x hn).trans (le_add_of_nonneg_right zero_le_one)))
    have h₂ : x-s ∉ S := by
      intro hn
      apply hx
      rw [mem_closedBall_zero_iff]
      exact (norm_le_norm_sub_add x s).trans (add_le_add (hR _ hn) hs)
    rw [indicator_of_notMem hx,hz x h₁,hz (x-s) h₂,zero_mul,sub_zero,norm_zero]
  rw [integral_indicator_const _ hu.measurableSet,smul_eq_mul]
  unfold B
  ring

lemma mean_shift (c : Vec ι) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Vec ι → ℝ) (M : ℝ), Continuous F → (∀ x, |F x| ≤ M) →
      ∀ s : Vec ι, ‖s‖ ≤ 1 →
      |mean c r (fun x => F (x+s)) - mean c r F| ≤ C * M * ‖s‖ := by
  obtain ⟨C,hp,h⟩ := (regular (compact c hr) (smooth c r)).shift_bound
  exact ⟨C,hp,fun F M hf => h F M hf.measurable⟩

end Tight.Kernel
#print axioms Tight.Kernel.Regular.shift_bound
#print axioms Tight.Kernel.mean_shift
