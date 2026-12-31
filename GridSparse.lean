import GridHessian

/-! 直接在光滑表上沿正稀疏方向延长到可用区间的末端。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open Filter Topology Set MeasureTheory
variable {g : Mesh} {x z : g.Space} {η σ r T A κ : ℝ} {y : g.Var → ℝ}

lemma Widths.scale (_h : Widths η σ) (b : ℝ) (F : g.Space → ℝ) (x : g.Space) :
    mollify η σ (fun z => b * F z) x = b * mollify η σ F x := by
  have he (c : g.Space) :
      narrow σ (fun z => b * F z) c = b * narrow σ F c := by
    unfold narrow Kernel.mean
    simp_rw [mul_left_comm _ b,integral_const_mul]
  have he' (c : g.Space) :
      alongPairs η σ (fun z => b * F z) c = b * alongPairs η σ F c := by
    unfold alongPairs Kernel.mean
    simp_rw [he,mul_left_comm _ b,integral_const_mul]
  unfold mollify Kernel.mean
  simp_rw [he',mul_left_comm _ b,integral_const_mul]

lemma Noise.arg_segment (w : g.Noise) (x z : g.Space) (η σ r : ℝ) :
    w.arg η σ (segment x z r) = segment (w.arg η σ x) (w.arg η σ z) r := by
  ext i
  rcases i with _ | j <;>
    simp only [segment,Noise.arg,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] <;> ring

lemma sparse_safe (hx : Inside x) (hT : 0 ≤ T)
    (hb : (1+η)*(x none + T)+2*η ≤ g.L) :
    safe η σ (x + T • stepVec none) := by
  intro w hw i
  have he := (hw.interior hx i).trans (hw.arg_mono (le_bump x hT none) i)
  refine ⟨le_trans (by linarith only [hw.hη]) he,?_⟩
  rcases i with _ | ⟨j,b⟩
  · rw [Noise.arg,cap,Nat.cast_mul,mul_comm (g.L : ℝ)]
    apply mul_le_mul_of_nonneg_left _ g.mpos.le
    simp only [Pi.add_apply,Pi.smul_apply,stepVec,Pi.single_eq_same,smul_eq_mul,mul_one]
    exact (add_le_add (mul_le_mul_of_nonneg_right hw.theta.2 (add_nonneg (hx _).1 hT))
      hw.bias.2).trans hb
  have he' : w.arg η σ (x + T • stepVec none) (some (j,b)) = w.arg η σ x (some (j,b)) := by
    simp [Noise.arg,stepVec]
  rw [he']
  exact mul_le_of_le_one_right g.mpos.le
    ((hw.dense hx _ _).2.trans (sub_le_self _ (by linarith only [hw.hη])))

namespace Feas
variable (hy : g.Feas y) (h : Widths η σ)
include hy h

lemma smooth_decay (k : Bool) (hx : safe η σ x) (hz : safe η σ z) (hxz : x ≤ z)
    (hr : r ∈ Icc (0:ℝ) 1) :
    (1-r)*smoothTable η σ y k x ≤ smoothTable η σ y k (segment x z r) := by
  unfold smoothTable
  rw [← h.scale]
  apply h.compare (continuous_const.mul (extend_cont _)) (extend_cont _)
  intro w hw
  have ht := hx w hw
  have hu := hz w hw
  have hv := hw.arg_mono hxz
  simp only [w.arg_segment,Pi.mul_apply,extend,ht.clip_eq,(segment_in ht hu hv hr).clip_eq]
  exact (le_add_of_nonneg_right (mul_nonneg hr.1 (hy.interp_U_nonneg k hu))).trans
    (hy.chord k ht hu hv hr)

lemma b_tangent (k : Bool) (hx : Inside x) (hT : 0 < T)
    (hb : (1+η)*(x none + T)+2*η ≤ g.L) :
    -smoothTable η σ y k x ≤ T * part (smoothTable η σ y k) none x := by
  have hx' : safe η σ x := fun w hw => hw.inside hx
    ((hw.sparse hx).2.trans (by
      linarith only [hb, mul_pos (show 0 < 1+η by linarith only [h.he]) hT]))
  have hv := sparse_safe (σ := σ) hx hT.le hb
  let F := smoothTable η σ y k
  have hh (s : ℝ) (hs : 0 < s) (hs' : s < T) :
      -F x ≤ T * (s⁻¹ * (F (x + s • stepVec none) - F x)) := by
    have hr : s/T ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hs.le hT.le,(div_le_one hT).mpr hs'.le⟩
    have hl : (1-s/T)*F x ≤ F (x + s • stepVec none) := by
      simpa only [segment,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hT.ne'] using
        hy.smooth_decay h k hx' hv (le_bump x hT.le none) hr
    have hz := mul_le_mul_of_nonneg_left hl hT.le
    rw [← mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ hT.ne'] at hz
    field_simp
    linarith only [hz]
  apply ge_of_tendsto ((part_limit (smoothTable_contDiff h.he h.hs y k) x none).const_mul T)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hT)]
    with s hs hs'
  exact hh s hs hs'

lemma smooth_U_bound (h1 : y g.obj ≤ 1) (k : Bool) (hm : g.h ≤ η/2)
    (hx : Inside x) (ha : 1 ≤ A) (hb : (1+η)*x none+2*η ≤ A) (hL : A ≤ g.L) :
    smoothTable η σ y k x ≤ (1+A)/(g.minRate:ℝ)^2 + 2/η := by
  apply h.upper (extend_cont _)
  intro w hw
  have h' := (hw.sparse hx).2.trans hb
  have hz := hw.inside hx (h'.trans hL)
  rw [extend,hz.clip_eq]
  exact hy.U_uniform h1 k hz h.he (by linarith only [h.he']) hm (hw.sparse hx).1 ha h'

lemma smooth_b_lower (h1 : y g.obj ≤ 1) (k : Bool) (hm : g.h ≤ η/2)
    (hx : Inside x) (ha : 1 ≤ A) (hb : (1+η)*x none+2*η ≤ A) (hL : A < g.L) :
    -((1+η)*((1+A)/(g.minRate:ℝ)^2 + 2/η)/(g.L-A)) ≤
      part (smoothTable η σ y k) none x := by
  have hp : 0 < 1+η := by linarith only [h.he]
  have hl := sub_pos.mpr hL
  have he := hy.b_tangent h k hx (div_pos hl hp) (by
    rw [mul_add,mul_div_cancel₀ _ hp.ne']
    linarith only [hb])
  have hu := hy.smooth_U_bound h h1 k hm hx ha hb hL.le
  rw [← neg_div,div_le_iff₀ hl]
  rw [div_mul_eq_mul_div,le_div_iff₀ hp] at he
  linarith only [he,mul_le_mul_of_nonneg_left hu hp.le]

lemma b_kappa (h1 : y g.obj ≤ 1) (k : Bool) (hm : g.h ≤ η/2)
    (hx : Inside x) (ha : 1 ≤ A) (hb : (1+η)*x none+2*η ≤ A) (hL : A < g.L)
    (hc : (1+η)*((1+A)/(g.minRate:ℝ)^2 + 2/η) ≤ κ*(g.L-A)) :
    0 ≤ part (smoothTable η σ y k) none x + κ := by
  have hh := (div_le_iff₀ (sub_pos.mpr hL)).mpr hc
  linarith only [hh,hy.smooth_b_lower h h1 k hm hx ha hb hL]

end Feas
end Tight.FiniteLP.Mesh

#print axioms Tight.FiniteLP.Mesh.Feas.smooth_b_lower
#print axioms Tight.FiniteLP.Mesh.Feas.b_kappa
