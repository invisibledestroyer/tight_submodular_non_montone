import GridFaceEq

noncomputable section
namespace Tight.FiniteLP.Mesh
open Tight.Lift Tight.Saturation
open scoped ContDiff
variable (g : Mesh)

def target (i : Lift.Axis g.d) : g.Param := Fin.cases none some i.1

def chartSpeed (B : ℝ) (i : Lift.Axis g.d) (x : X g.d) :=
  if i.1 = 0 then P B (g.proj x 0) else weight (g.addPair 0) i

def secondFactor (B : ℝ) (i j : Lift.Axis g.d) (x : X g.d) :=
  if i.1 = 0 ∧ j.1 = 0 then Q B (g.proj x 0) else 0

lemma chartSpeed_range (B : ℝ) (i : Lift.Axis g.d) (x : X g.d) :
    0 ≤ g.chartSpeed B i x ∧ g.chartSpeed B i x ≤ 1 := by
  rcases i with ⟨j,b⟩
  cases j using Fin.cases with
  | zero => exact P_range _ _
  | succ j =>
    have hp : (0:ℝ) < g.p j := by exact_mod_cast (g.hp j).1
    cases b <;> simp [chartSpeed,weight] <;> constructor <;> linarith only [hp,g.plt j,(g.hp j).1,(g.hp j).2]

lemma chart_axis {B : ℝ} (hb : 0 < B) (x : X g.d) (i : Lift.Axis g.d) :
    HasDerivAt (fun t : ℝ => g.chart B (x+t • unitVec i))
      (g.chartSpeed B i x • paramVec (g.target i)) 0 := by
  apply hasDerivAt_pi.mpr
  rintro (_|j)
  · have hr := dr (g.addPair 0) x i
    have h : HasDerivAt (fun t : ℝ => ψ B (g.proj (x+t • unitVec i) 0))
        (P B (g.proj x 0) * radial i) 0 := by
      have hh := (ψ_deriv hb _).comp (0:ℝ) hr
      simpa only [zero_smul,add_zero,Function.comp_def,proj] using hh
    rcases i with ⟨k,b⟩
    cases k using Fin.cases <;> simpa [chart,faceParam,chartSpeed,radial,target,paramVec] using h
  · change HasDerivAt (fun t : ℝ => πq (g.addPair 0) (x+t • unitVec i) j.succ) _ _
    simp_rw [project_axis]
    rcases i with ⟨k,b⟩
    cases k using Fin.cases with
    | zero =>
      simpa [target,paramVec] using hasDerivAt_const (0:ℝ) (πq (g.addPair 0) x j.succ)
    | succ k =>
      by_cases h : j = k
      · subst j
        simpa [target,paramVec,chartSpeed,speed] using
          (((hasDerivAt_id' (0:ℝ)).const_mul (weight (g.addPair 0) (k.succ,b))).const_add
            (πq (g.addPair 0) x k.succ))
      simpa [target,paramVec,Pi.single_apply,h] using
        hasDerivAt_const (0:ℝ) (πq (g.addPair 0) x j.succ)

lemma chartSpeed_axis (B : ℝ) (x : X g.d) (i j : Lift.Axis g.d) :
    HasDerivAt (fun t : ℝ => g.chartSpeed B j (x+t • unitVec i)) (g.secondFactor B i j x) 0 := by
  by_cases hj : j.1 = 0
  · have h := (P_deriv B _).comp (0:ℝ) (dr (g.addPair 0) x i)
    by_cases hi : i.1 = 0 <;>
      simpa [chartSpeed,secondFactor,proj,radial,hj,hi,Function.comp_def] using h
  simpa [chartSpeed,secondFactor,hj] using hasDerivAt_const (0:ℝ) (weight (g.addPair 0) j)

variable {g} {F : g.Shared → ℝ} {B : ℝ}

lemma chart_deriv (hf : ContDiff ℝ ∞ F) (hb : 0 < B) (x : X g.d) (i : Lift.Axis g.d) :
    HasDerivAt (fun t : ℝ => F (g.chart B (x+t • unitVec i)))
      (g.chartSpeed B i x * dp (g.target i) F (g.chart B x)) 0 := by
  have h := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) (g.chart_axis hb x i)
  simpa only [zero_smul,add_zero,Function.comp_def,map_smul,smul_eq_mul,dp] using h

lemma chart_dir (hf : ContDiff ℝ ∞ F) (hb : 0 < B) (x : X g.d) (i : Lift.Axis g.d) :
    dir (F ∘ g.chart B) i x = g.chartSpeed B i x * dp (g.target i) F (g.chart B x) :=
  (dir_axis (hf.comp (g.chart_smooth B)) x i).unique (chart_deriv hf hb x i)

lemma dp_cd (hf : ContDiff ℝ ∞ F) (i : g.Param) : ContDiff ℝ ∞ (dp i F) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma chart_entry (hf : ContDiff ℝ ∞ F) (hb : 0 < B) (x : X g.d) (i j : Lift.Axis g.d) :
    entry (F ∘ g.chart B) x i j =
      g.secondFactor B i j x * dp (g.target j) F (g.chart B x) +
      g.chartSpeed B j x * (g.chartSpeed B i x * dp (g.target i) (dp (g.target j) F) (g.chart B x)) := by
  have h := entry_axis (hf.comp (g.chart_smooth B)) x i j
  simp only [chart_dir hf hb] at h
  have hd := (g.chartSpeed_axis B x i j).mul (chart_deriv (dp_cd hf (g.target j)) hb x i)
  simpa only [zero_smul,add_zero] using h.unique hd

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.chart_entry
