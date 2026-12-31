import GridResidual
import KernelPartial

/-! 将对角稠密横向误差写成固定核的平移平均。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open scoped ContDiff
variable {g : Mesh} {η σ : ℝ} {y : g.Var → ℝ}

def denseError (η σ : ℝ) (y : g.Var → ℝ) (j : Fin g.d) (w : g.Shared) :=
  (1-(g.p j:ℝ))*part (smoothTable η σ y false) (some (j,true)) (dup w) -
    g.p j * part (smoothTable η σ y false) (some (j,false)) (dup w)

def averaged (η : ℝ) (a : Stretch → ℝ) (K F : g.Shared → ℝ) (w : g.Shared) : ℝ :=
  Kernel.mean (middle η) (η/2)
    (fun θ => a θ * Kernel.corr K F (centerOf η (dup w) θ))

def central (g : Mesh) (η : ℝ) := Kernel.density (g.center η) (η/4)

lemma Widths.inner_dense (h : Widths η σ) (y : g.Var → ℝ) (j : Fin g.d)
    (w : g.Shared) (θ : Stretch) :
    Kernel.corr (g.central η) (transverse σ y j) (centerOf η (dup w) θ) =
    (1-(g.p j:ℝ))*firstMean η σ y (some (j,true)) (dup w) θ -
      g.p j * firstMean η σ y (some (j,false)) (dup w) θ := by
  let a := scaled η (dup w) θ
  let f (b : Bool) := fun u => part (tinyG σ y) (some (j,b)) (addShared a u)
  have hp : Continuous (fun u => (1-(g.p j:ℝ))*f true u) :=
    continuous_const.mul (shared_part_cont h.hs y _ a)
  have hn : Continuous (fun u => (g.p j:ℝ)*f false u) :=
    continuous_const.mul (shared_part_cont h.hs y _ a)
  unfold Kernel.corr transverse
  simp only [centerOf_eq (paired_dup w)]
  refine (Kernel.mean_sub (g.center η) (by linarith only [h.he] : 0 < η/4) hp hn).trans ?_
  rw [Kernel.mean_mul,Kernel.mean_mul]
  rfl

lemma Widths.dense_eq (h : Widths η σ) (y : g.Var → ℝ) (j : Fin g.d) :
    denseError η σ y j = averaged η (fun _ => 1-2*η) (g.central η) (transverse σ y j) := by
  funext w
  let f (b : Bool) := fun θ => (1-2*η) * firstMean η σ y (some (j,b)) (dup w) θ
  have hf (b) : Continuous (f b) := continuous_const.mul (h.first_cont y _ _)
  have hp : Continuous (fun θ => (1-(g.p j:ℝ))*f true θ) := continuous_const.mul (hf _)
  have hn : Continuous (fun θ => (g.p j:ℝ)*f false θ) := continuous_const.mul (hf _)
  rw [denseError,h.smooth_axis,h.smooth_axis]
  change (1-(g.p j:ℝ))*Kernel.mean (middle η) (η/2) (f true) -
    (g.p j:ℝ)*Kernel.mean (middle η) (η/2) (f false) = _
  rw [← Kernel.mean_mul,← Kernel.mean_mul,← Kernel.mean_sub _ (half_pos h.he) hp hn, averaged]
  congr 1
  funext θ
  rw [h.inner_dense]
  unfold f
  ring

abbrev Param (g : Mesh) := Option (Fin g.d)

def rate (η : ℝ) (i : g.Param) (θ : Stretch) : ℝ :=
  match i with
  | none => θ ()
  | some _ => 1-2*η

lemma rate_smooth (η : ℝ) (i : g.Param) : ContDiff ℝ ∞ (rate η i) := by
  cases i
  · exact contDiff_apply ℝ ℝ ()
  exact contDiff_const

lemma center_smooth (g : Mesh) (η : ℝ) :
    ContDiff ℝ ∞ (fun p : g.Shared × Stretch => centerOf η (dup p.1) p.2) := by
  apply contDiff_pi.mpr
  rintro (_ | j)
  · exact ((contDiff_apply ℝ ℝ ()).comp contDiff_snd).mul
      ((contDiff_apply ℝ ℝ none).comp contDiff_fst)
  exact contDiff_const.mul ((contDiff_apply ℝ ℝ (some j)).comp contDiff_fst)

def paramVec (i : g.Param) : g.Shared := Pi.single i 1

lemma center_axis (η : ℝ) (w : g.Shared) (i : g.Param) (t : ℝ) (θ : Stretch) :
    centerOf η (dup (w + t • paramVec i)) θ =
    centerOf η (dup w) θ + (rate η i θ*t) • paramVec i := by
  ext j
  cases i <;> cases j <;> simp [centerOf,rate,dup,paramVec] <;> ring

lemma averaged_smooth {F K : g.Shared → ℝ} {a : Stretch → ℝ}
    (he : 0 < η) (hf : Continuous F) (hk : Kernel.Test K) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (averaged η a K F) := by
  apply Kernel.mean_smooth (F := fun w θ => a θ * Kernel.corr K F (centerOf η (dup w) θ))
    (middle η) (half_pos he)
  exact (ha.comp contDiff_snd).mul ((hk.corr_smooth hf).comp (center_smooth g η))

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Widths.dense_eq
#print axioms Tight.FiniteLP.Mesh.averaged_smooth
