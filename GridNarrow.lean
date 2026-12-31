import GridBand

/-! 第 8.3 节，先做全维窄卷积再取偏导。只用统一的有限增量夹逼。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open Filter Topology Set
open scoped ContDiff
variable {g : Mesh} {x : g.Space} {η σ : ℝ} {y : g.Var → ℝ}

def tinyG (σ : ℝ) (y : g.Var → ℝ) : g.Space → ℝ := narrow σ (extend fun z => ev (g.U false z) y)
def tinyD (σ : ℝ) (y : g.Var → ℝ) : g.Space → ℝ := narrow σ (extend fun z => ev (g.D z) y)

lemma tinyG_smooth (h : 0 < σ) (y : g.Var → ℝ) : ContDiff ℝ ∞ (tinyG σ y) :=
  narrow_smooth h (extend_cont _)

lemma tinyD_smooth (h : 0 < σ) (y : g.Var → ℝ) : ContDiff ℝ ∞ (tinyD σ y) :=
  narrow_smooth h (extend_cont _)

namespace Feas
variable (hy : g.Feas y) (hw : Widths η σ) (hp : Paired x) (ha : Around x (Noise.width g σ))
include hy hw hp ha

lemma narrow_partial (i : g.Axis) :
    ev (g.s (indexAt x hp (Noise.width g σ)) i) y ≤ part (tinyG σ y) i x ∧
    part (tinyG σ y) i x ≤ ev (g.s (indexAt x hp (-Noise.width g σ)) i) y := by
  let p := indexAt x hp (-Noise.width g σ)
  let n := indexAt x hp (Noise.width g σ)
  let F := extend fun z => ev (g.U false z) y
  have hc (a : g.Space) : Continuous (fun v => F (a-v)) :=
    (extend_cont _).comp (continuous_const.sub continuous_id)
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ),
      t⁻¹ * (tinyG σ y (x+t • stepVec i) - tinyG σ y x) ∈
        Icc (ev (g.s n i) y) (ev (g.s p i) y) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hw.hs))]
      with t ht ht'
    have ht₁ : 0 < t := ht
    have ht₂ : t ≤ σ/2 := le_of_lt ht'
    have hh (v : g.Space) (hv : ∀ j, |v j - (0 : g.Space) j| < σ/2) :=
      hy.narrow_inc hw i hp ha (v := v) (by simpa using hv) ht₁.le ht₂
    have hl : tinyG σ y x - tinyG σ y (x+t • stepVec i) ≤ -(t * ev (g.s n i) y) := by
      apply Kernel.mean_drop (half_pos hw.hs) (hc _) (hc _)
      intro v hv
      rw [← neg_sub,neg_le_neg_iff]
      exact (hh v hv).1
    have hu : tinyG σ y (x+t • stepVec i) - tinyG σ y x ≤ t * ev (g.s p i) y :=
      Kernel.mean_drop (half_pos hw.hs) (hc _) (hc _) fun v hv => (hh v hv).2
    rw [inv_mul_eq_div]
    exact ⟨(le_div_iff₀ ht₁).mpr (by linarith only [hl]),
      (div_le_iff₀ ht₁).mpr (by linarith only [hu])⟩
  exact isClosed_Icc.mem_of_tendsto (part_limit (tinyG_smooth hw.hs y) x i) he

lemma narrow_D_top :
    tinyD σ y x ≤ ev (g.s (indexAt x hp (-Noise.width g σ)) none) y := by
  let p := indexAt x hp (-Noise.width g σ)
  let F := extend fun z => ev (g.D z) y
  have hc : Continuous (fun v => F (x-v)) := (extend_cont _).comp (continuous_const.sub continuous_id)
  refine le_trans (Kernel.mean_le (c := (0 : g.Space)) (half_pos hw.hs)
    hc (continuous_const (y := ev (g.s p none) y)) ?_) (Kernel.mean_const _ (half_pos hw.hs) _).le
  intro v hv
  have hd (i : g.Axis) : |(x-v) i - x i| ≤ σ := by
    have he : |v i| < σ/2 := by simpa using hv i
    rw [Pi.sub_apply,sub_right_comm,sub_self,zero_sub,abs_neg]
    exact he.le.trans (half_le_self hw.hs.le)
  have hi := ha.nearby (z := x-v) (fun i => (hd i).trans (by
    unfold Noise.width
    linarith only [g.h_pos]))
  have hs := sandwich hp ha hw.hs.le le_rfl hd hi.cell
  have hl : loc p.val ≤ x-v := by
    intro i
    have hz : ((p.val i).val:ℝ) ≤ ((baseNode (x-v) i).val:ℝ) :=
      Nat.cast_le.mpr (Fin.le_def.mp (hs.pa i))
    exact (div_le_iff₀' g.mpos).mpr (hz.trans (sub_nonneg.mp (hi.cell i).2.1))
  have hm := hy.interp_D (loc_inside p.val) hi hl
  rw [interp_node] at hm
  change extend _ (x-v) ≤ _
  rw [extend,hi.clip_eq]
  exact hm.trans (hy.sparse_bound p)

lemma tiny_sparse {θ : ℝ} (ht : 1 ≤ θ) :
    tinyD σ y x - θ * part (tinyG σ y) none x ≤
      gap y (indexAt x hp (-Noise.width g σ)) (indexAt x hp (Noise.width g σ)) none := by
  have hl := (hy.narrow_partial hw hp ha none).1
  have hn := (hy.diff_nonneg _).trans (hy.sparse_bound (indexAt x hp (Noise.width g σ)))
  exact sub_le_sub (hy.narrow_D_top hw hp ha)
    ((le_mul_of_one_le_left hn ht).trans (mul_le_mul_of_nonneg_left hl (zero_le_one.trans ht)))

end Feas
end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Feas.narrow_partial
#print axioms Tight.FiniteLP.Mesh.Feas.tiny_sparse
