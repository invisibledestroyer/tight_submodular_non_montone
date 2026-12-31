import GridSmooth

/-! 第 (8.5) 式的实际平均值界及差表的反单调性。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open MeasureTheory
variable {g : Mesh} {x z : g.Space} {η σ : ℝ} {F G : g.Space → ℝ} {y : g.Var → ℝ}

structure Widths (η σ : ℝ) : Prop where
  he : 0 < η
  he' : η < 1/8
  hs : 0 < σ
  hs' : σ ≤ η/4

lemma contScaled (x : g.Space) (η : ℝ) : Continuous (scaled η x) :=
  (scaled_smooth g η).continuous.comp (continuous_const.prodMk continuous_id)

lemma contShared (x : g.Space) : Continuous (addShared x) :=
  (shared_smooth g).continuous.comp (continuous_const.prodMk continuous_id)

namespace Widths
variable (h : Widths η σ)
include h

lemma const (x : g.Space) (c : ℝ) : mollify η σ (fun _ => c) x = c := by
  have he := h.he
  simp only [mollify,alongPairs,narrow,Kernel.mean_const _ (half_pos h.hs),
    Kernel.mean_const _ (show 0 < η/4 by positivity),Kernel.mean_const _ (half_pos he)]

lemma compare (hf : Continuous F) (hg : Continuous G)
    (hp : ∀ w : g.Noise, w.Support η σ → F (w.arg η σ x) ≤ G (w.arg η σ z)) :
    mollify η σ F x ≤ mollify η σ G z := by
  apply Kernel.mean_le (half_pos h.he)
    ((pairs_smooth h.he h.hs hf).continuous.comp (contScaled x η))
    ((pairs_smooth h.he h.hs hg).continuous.comp (contScaled z η))
  intro θ hθ
  apply Kernel.mean_le (show 0 < η/4 by linarith only [h.he])
    ((narrow_smooth h.hs hf).continuous.comp (contShared (scaled η x θ)))
    ((narrow_smooth h.hs hg).continuous.comp (contShared (scaled η z θ)))
  intro u hu
  apply Kernel.mean_le (half_pos h.hs)
    (hf.comp (continuous_const.sub continuous_id)) (hg.comp (continuous_const.sub continuous_id))
  intro v hv
  simp only [Function.comp_apply,perturb_eq η h.hs]
  exact hp _ (perturb_support h.he h.he' h.hs h.hs' hθ hu hv)

lemma lower (hf : Continuous F) {c : ℝ}
    (hp : ∀ w : g.Noise, w.Support η σ → c ≤ F (w.arg η σ x)) :
    c ≤ mollify η σ F x := by
  exact (h.const x c).ge.trans (h.compare (x := x) continuous_const hf hp)

lemma upper (hf : Continuous F) {c : ℝ}
    (hp : ∀ w : g.Noise, w.Support η σ → F (w.arg η σ x) ≤ c) :
    mollify η σ F x ≤ c :=
  (h.compare (z := x) hf continuous_const hp).trans_eq (h.const x c)

lemma sub (hf : Continuous F) (hg : Continuous G) (x : g.Space) :
    mollify η σ (F-G) x = mollify η σ F x - mollify η σ G x := by
  have he := h.he
  have hs := h.hs
  have hh : 0 < η/4 := by positivity
  have e₁ (z : g.Space) : narrow σ (F-G) z = narrow σ F z - narrow σ G z := by
    unfold narrow Kernel.mean
    simp only [Pi.sub_apply,mul_sub]
    exact integral_sub (Kernel.weighted _ (half_pos hs) (hf.comp (continuous_const.sub continuous_id)))
      (Kernel.weighted _ (half_pos hs) (hg.comp (continuous_const.sub continuous_id)))
  have e₂ (z : g.Space) : alongPairs η σ (F-G) z = alongPairs η σ F z - alongPairs η σ G z := by
    unfold alongPairs Kernel.mean
    simp only [e₁,mul_sub]
    exact integral_sub (Kernel.weighted _ hh ((narrow_smooth hs hf).continuous.comp (contShared z)))
      (Kernel.weighted _ hh ((narrow_smooth hs hg).continuous.comp (contShared z)))
  unfold mollify Kernel.mean
  simp only [e₂,mul_sub]
  exact integral_sub (Kernel.weighted _ (half_pos he)
    ((pairs_smooth he hs hf).continuous.comp (contScaled x η)))
    (Kernel.weighted _ (half_pos he) ((pairs_smooth he hs hg).continuous.comp (contScaled x η)))

lemma diff (y : g.Var → ℝ) (x : g.Space) :
    smoothTable η σ y true x - smoothTable η σ y false x =
      mollify η σ (extend fun v => ev (g.D v) y) x := by
  unfold smoothTable
  rw [← h.sub (extend_cont _) (extend_cont _)]
  congr 2
  funext t
  exact table_sub y (clip t)

end Widths

lemma Noise.Support.arg_mono {w : g.Noise} (hw : w.Support η σ) (hx : x ≤ z) :
    w.arg η σ x ≤ w.arg η σ z := by
  rintro (_ | j)
  · exact add_le_add (mul_le_mul_of_nonneg_left (hx none) (zero_le_one.trans hw.theta.1)) le_rfl
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hx (some j))
    (by linarith only [hw.small] : 0 ≤ 1-2*η)) le_rfl) le_rfl

lemma clip_mono (hx : x ≤ z) : clip x ≤ clip z :=
  fun i => max_le_max le_rfl (min_le_min (hx i) le_rfl)

namespace Feas
variable (hy : g.Feas y) (h : Widths η σ)
include hy h

lemma smooth_nonneg (k : Bool) (x : g.Space) : 0 ≤ smoothTable η σ y k x :=
  h.lower (extend_cont _) (fun _ _ => hy.interp_U_nonneg k (clip_inside _))

lemma smooth_D_nonneg (x : g.Space) :
    0 ≤ smoothTable η σ y true x - smoothTable η σ y false x := by
  rw [h.diff]
  exact h.lower (extend_cont _) (fun _ _ => hy.interp_D_nonneg (clip_inside _))

lemma smooth_D_mono (hx : x ≤ z) :
    smoothTable η σ y true z - smoothTable η σ y false z ≤
    smoothTable η σ y true x - smoothTable η σ y false x := by
  rw [h.diff,h.diff]
  exact h.compare (extend_cont _) (extend_cont _) fun w hw =>
    hy.interp_D (clip_inside _) (clip_inside _) (clip_mono (hw.arg_mono hx))

lemma smooth_G (h1 : y g.obj ≤ 1) (hm : 3*η ≤ (g.minRate:ℝ))
    (hx : Inside x) (hb : x none ≤ 1)
    (hd : ∀ j, x (some (j,true)) ≤ g.p j) (he : Paired x) :
    smoothTable η σ y false x ≤ (1 + 3/(g.minRate:ℝ) * η) * y g.obj +
      48/(η*(g.minRate:ℝ)^2) * (g.h + σ) := by
  apply h.upper (extend_cont _)
  intro w hw
  rw [extend,(hw.inside_short hx hb).clip_eq]
  exact hw.G hy h1 hm hx hb hd he

lemma smooth_H : (1-2*η)^2 ≤ smoothTable η σ y true (loc g.corner) := by
  apply h.lower (extend_cont _)
  intro w hw
  have hb : loc g.corner none ≤ 1 := by simp [loc,corner]
  rw [extend,(hw.inside_short (loc_inside _) hb).clip_eq]
  exact hw.H hy

lemma smooth_D_bound (h1 : y g.obj ≤ 1) (hm : g.h ≤ η/2) (hx : Inside x)
    (hb : (1+η) * x none + 2*η ≤ g.L) :
    smoothTable η σ y true x - smoothTable η σ y false x ≤ 2/η := by
  rw [h.diff]
  apply h.upper (extend_cont _)
  intro w hw
  have hi := hw.inside hx ((hw.sparse hx).2.trans hb)
  rw [extend,hi.clip_eq]
  exact hy.D_uniform h1 hi h.he (by linarith only [h.he']) hm (hw.sparse hx).1

end Feas
end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Feas.smooth_G
#print axioms Tight.FiniteLP.Mesh.Feas.smooth_H
#print axioms Tight.FiniteLP.Mesh.Feas.smooth_D_mono
#print axioms Tight.FiniteLP.Mesh.Feas.smooth_D_bound
