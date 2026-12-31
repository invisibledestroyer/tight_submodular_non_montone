import GridSigned
import KernelDiff

/-! 两个外层积分的坐标导数。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open scoped ContDiff
variable {g : Mesh} {F : g.Space → ℝ} {η σ : ℝ} {y : g.Var → ℝ}

lemma part_line (hf : ContDiff ℝ ∞ F) (x : g.Space) (b : ℝ) (i : g.Axis) (a : ℝ) :
    HasDerivAt (fun t : ℝ => F (x + (b*t) • stepVec i))
      (b * part F i (x+(b*a) • stepVec i)) a := by
  have h : HasDerivAt (fun t : ℝ => x + (b*t) • stepVec i) (b • stepVec i) a := by
    simpa only [mul_one] using
      ((((hasDerivAt_id' a).const_mul b).smul_const (stepVec i)).const_add x)
  have hd := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a h
  simpa only [Function.comp_def,map_smul,smul_eq_mul,part] using hd

lemma part_axis (hf : ContDiff ℝ ∞ F) (x : g.Space) (i : g.Axis) :
    HasDerivAt (fun t : ℝ => F (x + t • stepVec i)) (part F i x) 0 := by
  simpa using part_line hf x 1 i 0

lemma mean_axis {ι : Type} [Fintype ι] (c : Kernel.Vec ι) {r : ℝ} (hr : 0 < r)
    (hf : ContDiff ℝ ∞ F) (i : g.Axis)
    {v : Kernel.Vec ι → g.Space} {b : Kernel.Vec ι → ℝ}
    (hv : Continuous v) (hb : Continuous b) :
    HasDerivAt (fun t : ℝ => Kernel.mean c r (fun w => F (v w + (b w*t) • stepVec i)))
      (Kernel.mean c r (fun w => b w * part F i (v w))) 0 := by
  have h : Continuous (fun q : ℝ × Kernel.Vec ι =>
      v q.2 + (b q.2*q.1) • stepVec i) :=
    (hv.comp continuous_snd).add (((hb.comp continuous_snd).mul continuous_fst).smul continuous_const)
  have he := Kernel.mean_deriv c hr
    (F := fun t w => F (v w + (b w*t) • stepVec i))
    (D := fun t w => b w * part F i (v w + (b w*t) • stepVec i))
    (hf.continuous.comp h)
    ((hb.comp continuous_snd).mul ((part_smooth hf i).continuous.comp h))
    (fun t w => part_line hf (v w) (b w) i t) 0
  simpa only [mul_zero,zero_smul,add_zero] using he

lemma addShared_axis (x : g.Space) (i : g.Axis) (t : ℝ) (u : g.Shared) :
    addShared (x+t • stepVec i) u = addShared x u + t • stepVec i := by
  ext j
  simp only [addShared,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def factor (η : ℝ) (i : g.Axis) (θ : Stretch) : ℝ :=
  match i with
  | none => θ ()
  | some _ => 1-2*η

lemma factor_cont (η : ℝ) (i : g.Axis) : Continuous (factor η i) := by
  cases i
  · exact continuous_apply _
  exact continuous_const

lemma scaled_axis (η : ℝ) (x : g.Space) (i : g.Axis) (t : ℝ) (θ : Stretch) :
    scaled η (x+t • stepVec i) θ = scaled η x θ + (factor η i θ*t) • stepVec i := by
  ext j
  cases i <;> cases j <;> simp [scaled,factor,stepVec] <;> ring

namespace Widths
variable (h : Widths η σ)
include h

lemma pairs_axis (hf : Continuous F) (x : g.Space) (i : g.Axis) :
    part (alongPairs η σ F) i x =
      Kernel.mean (g.center η) (η/4) (fun u => part (narrow σ F) i (addShared x u)) := by
  have he := mean_axis (g.center η) (by linarith only [h.he] : 0 < η/4)
    (narrow_smooth h.hs hf) i (contShared x) (continuous_const (y := (1:ℝ)))
  simp only [one_mul] at he
  apply (part_axis (pairs_smooth h.he h.hs hf) x i).unique
  simp only [alongPairs,addShared_axis]
  exact he

lemma mollify_axis (hf : Continuous F) (x : g.Space) (i : g.Axis) :
    part (mollify η σ F) i x = Kernel.mean (middle η) (η/2)
      (fun θ => factor η i θ * part (alongPairs η σ F) i (scaled η x θ)) := by
  apply (part_axis (mollify_smooth h.he h.hs hf) x i).unique
  simp only [mollify,scaled_axis]
  exact mean_axis _ (half_pos h.he) (pairs_smooth h.he h.hs hf) i
    (contScaled x η) (factor_cont η i)

lemma smooth_axis (y : g.Var → ℝ) (x : g.Space) (i : g.Axis) :
    part (smoothTable η σ y false) i x = Kernel.mean (middle η) (η/2)
      (fun θ => factor η i θ * Kernel.mean (g.center η) (η/4)
        (fun u => part (tinyG σ y) i (addShared (scaled η x θ) u))) := by
  unfold smoothTable
  rw [h.mollify_axis (extend_cont _)]
  simp_rw [h.pairs_axis (extend_cont _)]
  rfl

end Widths
end Tight.FiniteLP.Mesh

#print axioms Tight.FiniteLP.Mesh.Widths.smooth_axis
