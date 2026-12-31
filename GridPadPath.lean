import GridPullback

noncomputable section
namespace Tight.Lift
open Balance Real
open scoped ContDiff
variable {d : ℕ} (p : ListQ d)

def radial (i : Axis d) : ℝ := if i.1 = 0 then 1 else 0

lemma speed_eq (i : Axis d) : speed p i = radial i + weight p i := by
  by_cases h : i.1 = 0 <;> simp [speed,radial,weight,h]

lemma smooth_project : ContDiff ℝ ∞ (πq p) := by
  apply contDiff_pi.mpr
  intro j
  simp only [πq,project]
  split <;> fun_prop

lemma smooth_total : ContDiff ℝ ∞ (total (d := d)) := by
  unfold total
  fun_prop

lemma project_axis (x : X d) (i : Axis d) (t : ℝ) (j : Index d) :
    πq p (x+t • unitVec i) j =
      πq p x j + (if j = i.1 then speed p i * t else 0) := by
  by_cases hj : j = i.1
  · subst j
    by_cases h : i.1 = 0 <;> cases hb : i.2 <;>
      simp [πq,project,sparse,unitVec,h,hb,speed,weight] <;> ring
  simp [πq,project,sparse,unitVec,hj]

lemma project_zero (x : X d) (i : Axis d) (t : ℝ) :
    πq p (x+t • unitVec i) 0 = πq p x 0 + radial i * t := by
  rw [project_axis]
  by_cases h : i.1 = 0 <;> simp [radial,speed,h,Ne.symm]

lemma project_sum (x : X d) (i : Axis d) (t : ℝ) :
    total (πq p (x+t • unitVec i)) = total (πq p x) + weight p i * t := by
  unfold total
  simp_rw [project_axis]
  rw [Finset.sum_add_distrib]
  rcases i with ⟨i,b⟩
  cases i using Fin.cases with
  | zero => simp [weight]
  | succ i => simp [speed]

lemma dr (x : X d) (i : Axis d) :
    HasDerivAt (fun t : ℝ => πq p (x+t • unitVec i) 0) (radial i) 0 := by
  simp_rw [project_zero]
  simpa only [mul_one] using (((hasDerivAt_id' (0:ℝ)).const_mul (radial i)).const_add (πq p x 0))

lemma dw (x : X d) (i : Axis d) :
    HasDerivAt (fun t : ℝ => total (πq p (x+t • unitVec i))) (weight p i) 0 := by
  simp_rw [project_sum]
  simpa only [mul_one] using (((hasDerivAt_id' (0:ℝ)).const_mul (weight p i)).const_add (total (πq p x)))

def firstPad (K B : ℝ) (x : X d) := P₁ K B (πq p x)
def secondPad (τ : ℝ) (x : X d) := P₂ τ (πq p x)

lemma smooth_first (K B : ℝ) : ContDiff ℝ ∞ (firstPad p K B) := by
  have hp := smooth_project p
  have ht := smooth_total (d := d)
  unfold firstPad P₁
  fun_prop

lemma smooth_second (τ : ℝ) : ContDiff ℝ ∞ (secondPad p τ) := by
  have hp := smooth_project p
  have ht := smooth_total (d := d)
  unfold secondPad P₂
  fun_prop

end Tight.Lift
#print axioms Tight.Lift.project_sum
#print axioms Tight.Lift.smooth_second
