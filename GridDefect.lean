import GridPadSign

noncomputable section
namespace Tight.Lift
open Tight.Balance
open scoped ContDiff
variable {d : ℕ} (u : W d) (F : X d → ℝ)

def normalVec (i : Index d) : X d :=
  if sparse i then unitVec (i,true) - unitVec (i,false) else
    (1-u i) • unitVec (i,true) - u i • unitVec (i,false)

lemma transverse_line (w : W d) (i : Index d) (t : ℝ) :
    line sparse u w i t = diagonal sparse u w + t • normalVec u i := by
  funext j
  by_cases hj : j = i
  · subst j
    cases h : sparse i <;> ext <;> simp [line,diagonal,normalVec,unitVec,h] <;> ring
  cases h : sparse i <;> simp [line,diagonal,normalVec,unitVec,h,hj]

lemma transverse_deriv (hf : ContDiff ℝ ∞ F) (w : W d) (i : Index d) :
    HasDerivAt (fun t => F (line sparse u w i t))
      (fderiv ℝ F (diagonal sparse u w) (normalVec u i)) 0 := by
  simp_rw [transverse_line]
  have h : HasDerivAt (fun t : ℝ => diagonal sparse u w + t • normalVec u i)
      (normalVec u i) 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (normalVec u i)).const_add (diagonal sparse u w))
  have hd := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  simpa only [Function.comp_def,zero_smul,add_zero] using hd

lemma defect_formula (hf : ContDiff ℝ ∞ F) (w : W d) (i : Index d) :
    defect sparse u F w i =
      if sparse i then dir F (i,true) (diagonal sparse u w) - dir F (i,false) (diagonal sparse u w)
      else (1-u i)*dir F (i,true) (diagonal sparse u w) -
        u i * dir F (i,false) (diagonal sparse u w) := by
  unfold defect
  rw [(transverse_deriv u F hf w i).deriv]
  cases h : sparse i <;> simp [normalVec,h,dir]

def correction (x : X d) := ∑ i, coefficient sparse u x i *
  defect sparse u F (project sparse u x) i

lemma correction_smooth (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun z : W d × X d => correction z.1 F z.2) := by
  have hp : ContDiff ℝ ∞ (fun z : W d × X d => project sparse z.1 z.2) := by
    apply contDiff_pi.mpr
    intro j
    simp only [project]
    split <;> fun_prop
  have ht : ContDiff ℝ ∞ (fun z : W d × X d =>
      diagonal sparse z.1 (project sparse z.1 z.2)) := by
    apply contDiff_pi.mpr
    intro j
    have hpj : ContDiff ℝ ∞ (fun z : W d × X d => project sparse z.1 z.2 j) :=
      (contDiff_apply ℝ ℝ j).comp hp
    simp only [diagonal]
    split <;> fun_prop
  unfold correction
  apply ContDiff.sum
  intro i _
  have hc : ContDiff ℝ ∞ (fun z : W d × X d => coefficient sparse z.1 z.2 i) := by
    simp only [coefficient]
    split <;> fun_prop
  have hd (b : Bool) := (dir_smooth hf (i,b)).comp ht
  apply hc.mul
  simp_rw [defect_formula _ F hf]
  split
  · exact (hd true).sub (hd false)
  exact ((contDiff_const.sub ((contDiff_apply ℝ ℝ i).comp contDiff_fst)).mul (hd true)).sub
    (((contDiff_apply ℝ ℝ i).comp contDiff_fst).mul (hd false))

end Tight.Lift
#print axioms Tight.Lift.transverse_deriv
#print axioms Tight.Lift.correction_smooth
