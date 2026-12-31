import GridAverages

/-! 射线的右导数比较给出插值的有限增量 DR。将不等式逐层积分。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open MeasureTheory Set
variable {g : Mesh} {x z u v : g.Space} {η σ : ℝ} {F : g.Space → ℝ} {y : g.Var → ℝ}

lemma Feas.increments (hy : g.Feas y) (k : Bool)
    (hx : Inside x) (hz : Inside z) (hu : Inside u) (hv : Inside v)
    (hxz : x ≤ z) (hxu : x ≤ u) (hzv : z ≤ v) (he : u-x = v-z) :
    table y k v - table y k z ≤ table y k u - table y k x := by
  let B := fun q => ev (g.U k q) y
  let f := fun r => interp B (segment z v r) - interp B (segment x u r)
  let d := fun r => raySlope B z v r - raySlope B x u r
  have hc (a b : g.Space) (ha : Inside a) (hb : Inside b) (h : a ≤ b) :
      ContinuousOn (fun r => interp B (segment a b r)) (Icc 0 1) :=
    (interp_cont B).comp
      (continuous_iff_continuousAt.mpr (fun r => (segment_deriv a b r).continuousAt)).continuousOn
      (fun _ hr => segment_in ha hb h hr)
  have hd (r : ℝ) (hr : r ∈ Ico (0:ℝ) 1) : HasDerivWithinAt f (d r) (Ici r) r :=
    (ray_right B hz hv hzv hr).sub (ray_right B hx hu hxu hr)
  have hl (r : ℝ) (hr : r ∈ Ico (0:ℝ) 1) : d r ≤ 0 := by
    have hh : segment x u r ≤ segment z v r := by
      unfold segment
      rw [he]
      exact add_le_add hxz le_rfl
    have hr' : r ∈ Icc (0:ℝ) 1 := ⟨hr.1,hr.2.le⟩
    apply sub_nonpos.mpr
    apply Finset.sum_le_sum
    intro i _
    rw [show v i - z i = u i - x i from congrFun he.symm i]
    exact mul_le_mul_of_nonneg_left
      (hy.interp_DR k i (segment_in hx hu hxu hr') (segment_in hz hv hzv hr') hh)
      (sub_nonneg.mpr (hxu i))
  have hh := slope_ceiling zero_le_one ((hc z v hz hv hzv).sub (hc x u hx hu hxu)) hd hl
  simp only [f,segment_one,segment_zero,mul_zero,add_zero] at hh
  change interp B v - interp B z ≤ interp B u - interp B x
  linarith only [hh]

lemma mean_diff_compare {ι : Type} [Fintype ι] {c : Kernel.Vec ι} {r : ℝ}
    {a b d e : Kernel.Vec ι → ℝ} (hr : 0 < r)
    (ha : Continuous a) (hb : Continuous b) (hd : Continuous d) (he : Continuous e)
    (hp : ∀ x, (∀ i, |x i - c i| < r) → a x - b x ≤ d x - e x) :
    Kernel.mean c r a - Kernel.mean c r b ≤ Kernel.mean c r d - Kernel.mean c r e := by
  have h := Kernel.mean_le (c := c) hr (ha.sub hb) (hd.sub he) hp
  unfold Kernel.mean at *
  simp only [mul_sub] at h
  rw [integral_sub (Kernel.weighted c hr ha) (Kernel.weighted c hr hb),
    integral_sub (Kernel.weighted c hr hd) (Kernel.weighted c hr he)] at h
  exact h

lemma Widths.diff_compare (h : Widths η σ) (hf : Continuous F)
    (hp : ∀ w : g.Noise, w.Support η σ → F (w.arg η σ v) - F (w.arg η σ z) ≤
      F (w.arg η σ u) - F (w.arg η σ x)) :
    mollify η σ F v - mollify η σ F z ≤ mollify η σ F u - mollify η σ F x := by
  have hθ (a : g.Space) : Continuous (fun t => alongPairs η σ F (scaled η a t)) :=
    (pairs_smooth h.he h.hs hf).continuous.comp (contScaled a η)
  apply mean_diff_compare (half_pos h.he) (hθ v) (hθ z) (hθ u) (hθ x)
  intro θ ht
  have hu (a : g.Space) : Continuous (fun t => narrow σ F (addShared (scaled η a θ) t)) :=
    (narrow_smooth h.hs hf).continuous.comp (contShared _)
  apply mean_diff_compare (show 0 < η/4 by linarith only [h.he]) (hu v) (hu z) (hu u) (hu x)
  intro j hj
  have hv (a : g.Space) : Continuous (fun t => F (addShared (scaled η a θ) j - t)) :=
    hf.comp (continuous_const.sub continuous_id)
  apply mean_diff_compare (half_pos h.hs) (hv v) (hv z) (hv u) (hv x)
  intro l hl
  simp only [perturb_eq η h.hs]
  exact hp _ (perturb_support h.he h.he' h.hs h.hs' ht hj hl)

def safe (η σ : ℝ) (x : g.Space) := ∀ w : g.Noise, w.Support η σ → Inside (w.arg η σ x)

lemma Feas.smooth_increments (hy : g.Feas y) (h : Widths η σ) (k : Bool)
    (hx : safe η σ x) (hz : safe η σ z) (hu : safe η σ u) (hv : safe η σ v)
    (hxz : x ≤ z) (hxu : x ≤ u) (hzv : z ≤ v) (he : u-x = v-z) :
    smoothTable η σ y k v - smoothTable η σ y k z ≤
      smoothTable η σ y k u - smoothTable η σ y k x := by
  apply h.diff_compare (extend_cont _)
  intro w hw
  simp only [extend,(hx w hw).clip_eq,(hz w hw).clip_eq,(hu w hw).clip_eq,(hv w hw).clip_eq]
  apply hy.increments k (hx _ hw) (hz _ hw) (hu _ hw) (hv _ hw) (hw.arg_mono hxz)
    (hw.arg_mono hxu) (hw.arg_mono hzv)
  funext i
  have e : u i - x i = v i - z i := congrFun he i
  rcases i with _ | j <;> simp only [Pi.sub_apply,Noise.arg]
  · linarith only [congrArg (fun a => w.θ * a) e]
  linarith only [congrArg (fun a => (1-2*η) * a) e]

end Tight.FiniteLP.Mesh

#print axioms Tight.FiniteLP.Mesh.Feas.increments
#print axioms Tight.FiniteLP.Mesh.Feas.smooth_increments
