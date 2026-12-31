import GridJump

/-! 第 8.3 节，固定 θ 后的对角共享平移积分。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open MeasureTheory
open scoped ContDiff
variable {g : Mesh} {x : g.Space} {η σ A C : ℝ} {y : g.Var → ℝ} {θ : Stretch}

def LocalKernel (g : Mesh) (η : ℝ) (K : g.Shared → ℝ) : Prop :=
  ∀ u, K u ≠ 0 → g.withinShared η u

lemma density_local (g : Mesh) (he : 0 < η) :
    g.LocalKernel η (Kernel.density (g.center η) (η/4)) :=
  fun _ hu j => (Kernel.dist (by positivity) hu j).le

lemma density_regular (g : Mesh) (he : 0 < η) :
    Kernel.Regular (Kernel.density (g.center η) (η/4)) :=
  Kernel.regular (Kernel.compact _ (by positivity)) (Kernel.smooth _ _)

lemma shift_norm (g : Mesh) {ℓ : ℝ} (hl : 0 ≤ ℓ) : ‖g.shiftAll ℓ‖ ≤ ℓ := const_shift_norm hl

namespace BaseRegion
variable (h : BaseRegion η σ A y x θ)
include h

lemma signed {K : g.Shared → ℝ} (hk : Kernel.Regular K) (hl : g.LocalKernel η K)
    (hc : Kernel.JumpCost K C) (j : Fin g.d) :
    |∫ u, K u * transverse σ y j (centerOf η x θ + u)| ≤
      C * g.slopeCap η A * Noise.width g σ := by
  have hp := g.slopeCap_pos h.widths.he h.ha
  have hs := g.shift_norm h.width.1
  let S₀ := S y (some (j,true)) (centerOf η x θ)
  have hm : Measurable S₀ := S_measurable _ _ _
  refine le_trans (hc.signed hk (Kernel.trim_measurable hm _) (Kernel.trim_bound hp.le S₀)
    (hs.trans h.width.2) ?_) (mul_le_mul_of_nonneg_left hs (mul_nonneg hc.1 hp.le))
  intro u hu
  unfold S₀
  rw [h.jump (hl u hu)]
  exact h.feas.tiny_dense h.widths _ (h.around (hl u hu)) j

lemma residual_bound
    (hc : Kernel.JumpCost (Kernel.density (g.center η) (η/4)) C) :
    Kernel.mean (g.center η) (η/4) (fun u => residual σ y θ (centerOf η x θ + u)) ≤
      C * g.slopeCap η A * Noise.width g σ := by
  have hp := g.slopeCap_pos h.widths.he h.ha
  have hs := g.shift_norm h.width.1
  let S₀ := S y none (centerOf η x θ)
  have hm : Measurable S₀ := S_measurable _ _ _
  have hf : Continuous (fun u => residual σ y θ (centerOf η x θ + u)) :=
    (residual_smooth h.widths.hs y θ).continuous.comp (continuous_const.add continuous_id)
  refine le_trans (hc.upper (density_regular g h.widths.he) (Kernel.trim_measurable hm _)
    (Kernel.trim_bound hp.le S₀) (hs.trans h.width.2)
    (Kernel.nn _ (show 0 < η/4 by linarith only [h.widths.he])) hf ?_)
    (mul_le_mul_of_nonneg_left hs (mul_nonneg hc.1 hp.le))
  intro u hu
  have hl := density_local g h.widths.he u hu
  unfold S₀
  rw [h.jump hl]
  exact h.feas.tiny_sparse h.widths (paired_dup _) (h.around hl) h.theta.1

end BaseRegion
end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.BaseRegion.signed
#print axioms Tight.FiniteLP.Mesh.BaseRegion.residual_bound
