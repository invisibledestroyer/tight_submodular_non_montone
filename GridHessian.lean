import GridIncrements

/-! 从有限增量到实际平均的 Hessian 符号，含闭盒边界。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open Filter Topology Set
open scoped ContDiff
variable {g : Mesh} {x z : g.Space} {η σ : ℝ} {y : g.Var → ℝ}

def stepVec (i : g.Axis) : g.Space := Pi.single i 1

lemma stepVec_range (i j : g.Axis) : 0 ≤ stepVec i j ∧ stepVec i j ≤ 1 := by
  simp only [stepVec,Pi.single_apply]
  split <;> norm_num

def Reach (η : ℝ) (x z : g.Space) : Prop := ∀ j, x j ≤ z j ∧ z j ≤ x j + η

lemma reach_zero (x : g.Space) {δ : ℝ} (hδ : 0 ≤ δ) : Reach δ x x :=
  fun _ => ⟨le_rfl,le_add_of_nonneg_right hδ⟩

lemma Reach.bump {δ t c : ℝ} (h : Reach δ x z) (ht : 0 ≤ t) (hc : δ+t ≤ c)
    (i : g.Axis) : Reach c x (z + t • stepVec i) := by
  intro j
  have h₁ := mul_nonneg ht (stepVec_range i j).1
  have h₂ := mul_le_of_le_one_right ht (stepVec_range i j).2
  change x j ≤ z j + t*stepVec i j ∧ z j + t*stepVec i j ≤ x j + c
  constructor <;> linarith only [h₁,h₂,hc,(h j).1,(h j).2]

lemma le_bump (x : g.Space) {t : ℝ} (ht : 0 ≤ t) (i : g.Axis) :
    x ≤ x + t • stepVec i :=
  fun j => le_add_of_nonneg_right (mul_nonneg ht (stepVec_range i j).1)

lemma safe_reach (hx : Inside x) (hb : (1+η)*x none + 2*η + 1 ≤ g.L)
    (hr : Reach (η/8) x z) : safe η σ z := by
  intro w hw i
  have hm := hw.arg_mono (show x ≤ z from fun j => (hr j).1)
  refine ⟨(le_trans (by linarith only [hw.hη]) (hw.interior hx i)).trans (hm i),?_⟩
  apply (le_div_iff₀' g.mpos).mp
  change w.arg η σ z i ≤ g.wall i
  rcases i with _ | ⟨j,b⟩
  · rw [sparse_wall]
    have he := mul_le_mul_of_nonneg_left (hr none).2 (zero_le_one.trans hw.theta.1)
    have he' := mul_le_mul_of_nonneg_right
      (show w.θ ≤ 2 by linarith only [hw.theta.2,hw.small]) hw.hη.le
    have hs := (hw.sparse hx).2
    rw [Noise.arg] at hs ⊢
    linarith only [hs,hb,he,he',hw.small]
  rw [dense_wall]
  have hd := (hw.dense hx j b).2
  have he := mul_le_mul_of_nonneg_left (hr (some (j,b))).2
    (show 0 ≤ 1-2*η by linarith only [hw.small])
  rw [Noise.arg] at hd ⊢
  linarith only [he,hd,sq_nonneg η,hw.hη]

def part (F : g.Space → ℝ) (i : g.Axis) (x : g.Space) : ℝ :=
  fderiv ℝ F x (stepVec i)

lemma part_limit {F : g.Space → ℝ} (hf : ContDiff ℝ ∞ F) (x : g.Space) (i : g.Axis) :
    Tendsto (fun t : ℝ => t⁻¹ * (F (x+t • stepVec i) - F x)) (𝓝[>] 0) (𝓝 (part F i x)) := by
  have hd : HasDerivAt (fun t : ℝ => x + t • stepVec i) (stepVec i) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (stepVec i)).const_add x)
  have hh := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  simpa [Function.comp_def,part] using hh.tendsto_slope_zero_right

lemma part_smooth {F : g.Space → ℝ} (hf : ContDiff ℝ ∞ F) (i : g.Axis) :
    ContDiff ℝ ∞ (part F i) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma part_part {F : g.Space → ℝ} (hf : ContDiff ℝ ∞ F) (x : g.Space) (i j : g.Axis) :
    part (part F j) i x = fderiv ℝ (fderiv ℝ F) x (stepVec i) (stepVec j) := by
  unfold part
  rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
    (differentiableAt_const _)]
  simp

namespace Feas
variable (hy : g.Feas y) (h : Widths η σ)
include hy h

lemma smooth_part_le (k : Bool) (i : g.Axis) (hx : Inside x)
    (hb : (1+η)*x none + 2*η + 1 ≤ g.L) (hr : Reach (η/16) x z) :
    part (smoothTable η σ y k) i z ≤ part (smoothTable η σ y k) i x := by
  have hf := smoothTable_contDiff h.he h.hs y k
  apply le_of_tendsto_of_tendsto (part_limit hf z i) (part_limit hf x i)
  have hp : 0 < η/16 := by linarith only [h.he]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)]
    with t ht hu
  have ht' : 0 < t := ht
  have hu' : t < η/16 := hu
  have hx' := reach_zero x hp.le
  have weak (a : g.Space) (ha : Reach (η/16) x a) : safe η σ a :=
    safe_reach hx hb (fun j => ⟨(ha j).1,by linarith only [(ha j).2,hp]⟩)
  have bump (a : g.Space) (ha : Reach (η/16) x a) : safe η σ (a+t • stepVec i) :=
    safe_reach hx hb (ha.bump ht'.le (by linarith only [hu']) i)
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ht'.le)
  exact hy.smooth_increments h k (weak _ hx') (weak _ hr) (bump _ hx') (bump _ hr)
    (fun j => (hr j).1) (le_bump _ ht'.le _) (le_bump _ ht'.le _) (by simp)

lemma smooth_hessian (k : Bool) (hx : Inside x) (hb : (1+η)*x none + 2*η + 1 ≤ g.L)
    (i j : g.Axis) :
    fderiv ℝ (fderiv ℝ (smoothTable η σ y k)) x (stepVec i) (stepVec j) ≤ 0 := by
  have hf := smoothTable_contDiff h.he h.hs y k
  rw [← part_part hf]
  apply le_of_tendsto (part_limit (part_smooth hf j) x i)
  have hp : 0 < η/16 := by linarith only [h.he]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)]
    with t ht hu
  have ht' : 0 < t := ht
  have hu' : t < η/16 := hu
  apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht'.le)
  exact sub_nonpos.mpr (hy.smooth_part_le h k j hx hb
    ((reach_zero x le_rfl).bump ht'.le (by simpa using hu'.le) i))

lemma smooth_D_part (x : g.Space) (i : g.Axis) :
    part (smoothTable η σ y true - smoothTable η σ y false) i x ≤ 0 := by
  have hf := (smoothTable_contDiff h.he h.hs y true).sub (smoothTable_contDiff h.he h.hs y false)
  apply le_of_tendsto (part_limit hf x i)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht))
    (sub_nonpos.mpr (hy.smooth_D_mono h (le_bump x (le_of_lt ht) i)))

end Feas
end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Feas.smooth_hessian
#print axioms Tight.FiniteLP.Mesh.Feas.smooth_D_part
