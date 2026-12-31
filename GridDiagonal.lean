import GridJetCost

/-! 第 (8.8) 式。稠密横向误差及其全部二阶以下对角导数有同一个网格无关的界。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open scoped ContDiff
variable {g : Mesh} {η σ A C : ℝ} {y : g.Var → ℝ} {w : g.Shared}

lemma KernelMeanAbs {F : Stretch → ℝ} (he : 0 < η) (hf : Continuous F)
    (hb : ∀ θ : Stretch, 1 ≤ θ () ∧ θ () ≤ 1+η → |F θ| ≤ C) :
    |Kernel.mean (middle η) (η/2) F| ≤ C := by
  have hh (θ : Stretch) (hθ : ∀ i, |θ i - middle η i| < η/2) :=
    abs_le.mp (hb θ (theta_range he hθ))
  have h1 := Kernel.mean_le (c := middle η) (half_pos he) continuous_const hf
    (fun θ hθ => (hh θ hθ).1)
  have h2 := Kernel.mean_le (c := middle η) (half_pos he) hf continuous_const
    (fun θ hθ => (hh θ hθ).2)
  rw [Kernel.mean_const _ (half_pos he)] at h1 h2
  exact abs_le.mpr ⟨h1,h2⟩

lemma Feas.dense_jets (hy : g.Feas y) (hw : Widths η σ) (h1 : y g.obj ≤ 1)
    (hx : Inside (dup w)) (hm : g.h ≤ η/32) (ha : 1 ≤ A)
    (hb : (1+η)*(dup w none)+2*η+1 ≤ A) (hL : A ≤ g.L)
    (j : Fin g.d) (l : List g.Param) (hl : l.length ≤ 2)
    (hc : Kernel.JumpCost (differentiated l (g.central η)) C) :
    |djet l (denseError η σ y j) w| ≤ 4 * (C * g.slopeCap η A * Noise.width g σ) := by
  rw [djet_formula hw]
  have hk := differentiated_test (central_test g hw.he) l
  have hF := (transverse_smooth hw.hs y j).continuous
  apply KernelMeanAbs hw.he
  · have hv : Continuous (fun θ => centerOf η (dup w) θ) :=
      (center_smooth g η).continuous.comp (continuous_const.prodMk continuous_id)
    exact (coeff_smooth η l).continuous.mul ((hk.corr_smooth hF).continuous.comp hv)
  intro θ ht
  have hr : BaseRegion η σ A y (dup w) θ :=
    ⟨hw,hy,h1,hx,paired_dup _,hm,ha,hb,hL,ht⟩
  have h₂ : |coeff η l θ| ≤ 4 := (coeff_bound l hw.he hw.he' ht).trans (by
    simpa [pow_two,show (2:ℝ)*2 = 4 by norm_num] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl)
  rw [abs_mul]
  exact mul_le_mul h₂ (hr.signed hk.reg (local_differentiated _ hw.he) hc j)
    (abs_nonneg _) (by norm_num)

/-- 允许所有相同维数、密度离两端至少 μ 的合法网格。 -/
theorem diagonal_estimates (d : ℕ) {μ : ℝ} (hμ : 0 < μ) (he : 0 < η) (ha : 1 ≤ A) :
    ∃ H : ℝ, 0 ≤ H ∧
    ∀ g : Mesh, g.d = d → μ ≤ g.minRate → A ≤ g.L → g.h ≤ η/32 →
    ∀ σ, Widths η σ → ∀ y : g.Var → ℝ, g.Feas y → y g.obj ≤ 1 →
    ∀ w : g.Shared, Inside (dup w) → (1+η)*(dup w none)+2*η+1 ≤ A →
      diffTable η σ y (dup w) - part (smoothTable η σ y false) none (dup w) ≤ H*(g.h+σ) ∧
      ∀ (j : Fin g.d) (l : List g.Param), l.length ≤ 2 →
        |djet l (denseError η σ y j) w| ≤ H*(g.h+σ) := by
  obtain ⟨C,hc,hk⟩ := shared_costs d he
  let M := ((1+A)/μ^2)/(η/8)
  have hm0 : 0 < M := by unfold M; positivity
  refine ⟨8*(C*M),by positivity,?_⟩
  intro g hd hp hL hm σ hw y hy h1 w hx hb
  have hcap : g.slopeCap η A ≤ M :=
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by linarith) (pow_pos hμ 2)
      (pow_le_pow_left₀ hμ.le hp _)) (by positivity)
  have he' := hw.hs
  have hg := g.h_pos
  have hw' : Noise.width g σ ≤ 2*(g.h+σ) := by unfold Noise.width; linarith
  have hn : 0 ≤ Noise.width g σ := by unfold Noise.width; positivity
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left hcap hc) hw' hn (mul_nonneg hc hm0.le)
  have hp' := mul_nonneg (mul_nonneg hc hm0.le) (add_nonneg hg.le he'.le)
  constructor
  · have h₀ : Kernel.JumpCost (Kernel.density (g.center η) (η/4)) C :=
      hk g hd [] (by simp)
    exact (hy.diagonal_residual hw h1 hx (paired_dup w) hm ha hb hL h₀).trans
      (by linarith only [hu,hp'])
  intro j l hl
  exact (hy.dense_jets hw h1 hx hm ha hb hL j l hl (hk g hd l hl)).trans
    (by linarith only [hu])

end Tight.FiniteLP.Mesh

#print axioms Tight.FiniteLP.Mesh.Feas.dense_jets
#print axioms Tight.FiniteLP.Mesh.diagonal_estimates
