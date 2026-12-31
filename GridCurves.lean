import GridMatch

/-! 二阶链式法则的坐标形式。在本文件里保留偏导的次序。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open Tight.Saturation
open scoped ContDiff
variable {g : Mesh} {B : ℝ} {F G : g.Space → ℝ}

def p2 (F : g.Space → ℝ) (i j : g.Axis) := part (part F j) i

lemma p2_smooth (hf : ContDiff ℝ ∞ F) (i j : g.Axis) :
    ContDiff ℝ ∞ (p2 F i j) := part_smooth (part_smooth hf j) i

lemma p2_mul (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) (i j : g.Axis) (x : g.Space) :
    p2 (F*G) i j x = p2 F i j x * G x + part F j x * part G i x +
      (part F i x * part G j x + F x * p2 G i j x) := by
  have h : part (F*G) j = part F j * G + F * part G j := funext (part_mul hf hg j)
  unfold p2
  rw [h,part_add (F := part F j * G) (G := F * part G j) ((part_smooth hf j).mul hg) (hf.mul (part_smooth hg j)),
    part_mul (part_smooth hf j) hg, part_mul hf (part_smooth hg j)]

lemma p2_sub (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) (i j : g.Axis) (x : g.Space) :
    p2 (F-G) i j x = p2 F i j x - p2 G i j x := by
  have h : part (F-G) j = part F j - part G j := funext (part_sub hf hg j)
  unfold p2
  rw [h,part_sub (part_smooth hf j) (part_smooth hg j)]

lemma transfer_smooth (B : ℝ) (j : g.Axis) : ContDiff ℝ ∞ (transfer B j) := by
  cases j
  · exact (P_smooth B).comp (contDiff_apply ℝ ℝ none)
  exact contDiff_const

lemma part_transfer (B : ℝ) (j i : g.Axis) (x : g.Space) :
    part (transfer B j) i x = Q B (x none) * stepVec i none * stepVec j none := by
  cases j with
  | none =>
    simpa [transfer,stepVec] using part_scalar (P_smooth B) x (P_deriv B _) i
  | some j =>
    change part (fun _ : g.Space => (1:ℝ)) i x = _
    simp [part,stepVec]

lemma p2_cut (hB : 0 < B) (hf : ContDiff ℝ ∞ F) (i j : g.Axis) (x : g.Space) :
    p2 (F ∘ cut B) i j x = Q B (x none) * stepVec i none * stepVec j none *
        part F j (cut B x) + transfer B j x * (transfer B i x * p2 F i j (cut B x)) := by
  have h : part (F ∘ cut B) j = transfer B j * (part F j ∘ cut B) :=
    funext (part_cut hB hf j)
  unfold p2
  rw [h,part_mul (transfer_smooth B j) ((part_smooth hf j).comp (cut_smooth g B)),
    part_transfer,part_cut hB (part_smooth hf j)]
  rfl

lemma p2_transfer (B : ℝ) (i j : g.Axis) (x : g.Space) :
    p2 (transfer B (none : g.Axis)) i j x = R B (x none) * stepVec i none * stepVec j none := by
  have he : part (transfer B (none : g.Axis)) j =
      fun y : g.Space => Q B (y none) * stepVec j none :=
    funext fun y => part_scalar (P_smooth B) y (P_deriv B _) j
  unfold p2
  rw [he]
  have h := (scalar_axis x (Q_deriv B _) i).mul_const (stepVec j none)
  have hc := part_smooth (transfer_smooth B (none : g.Axis)) j
  rw [he] at hc
  exact (part_axis hc x i).unique h

lemma p2_damp (hB : 0 < B) (hf : ContDiff ℝ ∞ F) (i j : g.Axis) (x : g.Space) :
    p2 (damp B F) i j x =
      R B (x none) * stepVec i none * stepVec j none * F (cut B x) +
      Q B (x none) * stepVec j none * (transfer B i x * part F i (cut B x)) +
      (Q B (x none) * stepVec i none * (transfer B j x * part F j (cut B x)) +
      P B (x none) * (Q B (x none) * stepVec i none * stepVec j none *
        part F j (cut B x) + transfer B j x * (transfer B i x * p2 F i j (cut B x)))) := by
  change p2 (transfer B (none : g.Axis) * (F ∘ cut B)) i j x = _
  rw [p2_mul (transfer_smooth B _) (hf.comp (cut_smooth g B)),p2_transfer,
    part_transfer,part_transfer,part_cut hB hf,part_cut hB hf,p2_cut hB hf]
  simp [stepVec,transfer]

def addSlope (κ : ℝ) (F : g.Space → ℝ) (x : g.Space) := F x + κ * x none

lemma addSlope_smooth (κ : ℝ) (hf : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (addSlope κ F) :=
  hf.add (contDiff_const.mul (contDiff_apply ℝ ℝ none))

lemma part_addSlope (κ : ℝ) (hf : ContDiff ℝ ∞ F) (i : g.Axis) (x : g.Space) :
    part (addSlope κ F) i x = part F i x + κ*stepVec i none := by
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const (stepVec i none)).const_add (x none)
  rw [one_mul] at hd
  exact (part_axis (addSlope_smooth κ hf) x i).unique ((part_axis hf x i).add (hd.const_mul κ))

lemma p2_addSlope (κ : ℝ) (hf : ContDiff ℝ ∞ F) (i j : g.Axis) (x : g.Space) :
    p2 (addSlope κ F) i j x = p2 F i j x := by
  have h : part (addSlope κ F) j = fun y => part F j y + κ*stepVec j none :=
    funext (part_addSlope κ hf j)
  have hc := part_smooth (addSlope_smooth κ hf) j
  unfold p2
  rw [h] at hc ⊢
  exact (part_axis hc x i).unique ((part_axis (part_smooth hf j) x i).add_const _)

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.p2_addSlope
#print axioms Tight.FiniteLP.Mesh.p2_damp
