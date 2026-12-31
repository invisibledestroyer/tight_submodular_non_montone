import GridRecipe

noncomputable section
open scoped ContDiff
namespace Tight.Lift
variable {d : ℕ} {F : X d → ℝ}

def dir (F : X d → ℝ) (i : Axis d) (x : X d) := fderiv ℝ F x (unitVec i)

lemma dir_smooth (hf : ContDiff ℝ ∞ F) (i : Axis d) : ContDiff ℝ ∞ (dir F i) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma dir_axis (hf : ContDiff ℝ ∞ F) (x : X d) (i : Axis d) :
    HasDerivAt (fun t : ℝ => F (x+t • unitVec i)) (dir F i x) 0 := by
  have hd : HasDerivAt (fun t : ℝ => x+t • unitVec i) (unitVec i) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (unitVec i)).const_add x)
  have h := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  simpa only [Function.comp_def,zero_smul,add_zero,dir] using h

lemma dir_dir (hf : ContDiff ℝ ∞ F) (x : X d) (i j : Axis d) :
    dir (dir F j) i x = entry F x i j := by
  unfold dir entry
  rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
    (differentiableAt_const _)]
  simp

lemma entry_axis (hf : ContDiff ℝ ∞ F) (x : X d) (i j : Axis d) :
    HasDerivAt (fun t : ℝ => dir F j (x+t • unitVec i)) (entry F x i j) 0 :=
  (dir_axis (dir_smooth hf j) x i).congr_deriv (dir_dir hf x i j)

end Tight.Lift
namespace Tight.FiniteLP.Mesh.Recipe
open Tight.Lift Real
variable {g : Mesh} (S : Recipe g)

def decay (a : ℝ) := Real.exp (-(a/S.ρ))

lemma decay_deriv (a : ℝ) : HasDerivAt S.decay (S.decay a * (-(1/S.ρ))) a :=
  (((hasDerivAt_id' a).div_const S.ρ).neg).exp

lemma arm_deriv (a : ℝ) : HasDerivAt S.arm (S.decay a) a := by
  apply (((S.decay_deriv a).const_sub 1).const_mul S.ρ).congr_deriv
  have hp := S.hr
  field_simp

lemma arm_bounds {a : ℝ} (ha : 0 ≤ a) : 0 ≤ S.arm a ∧ S.arm a ≤ S.ρ := by
  have h := exp_bound (div_nonneg ha S.hr.le)
  exact ⟨mul_nonneg S.hr.le h.1,mul_le_of_le_one_right S.hr.le h.2.2⟩

lemma dir_old (x : X g.d) (i : g.Axis) :
    dir S.V (g.oldAxis i) x = part S.base i (g.rest x) + (x 0).1*part S.d₀ i (g.rest x) +
      S.arm (x 0).1 * part S.gapL i (g.rest x) := by
  have hv := dir_axis S.smooth_V x (g.oldAxis i)
  simp only [V,g.rest_move,g.a_fixed] at hv
  exact hv.unique (((part_axis S.smooth_base _ i).add
    ((part_axis S.smooth_d₀ _ i).const_mul _)).add ((part_axis S.smooth_gap _ i).const_mul _))

lemma dir_a (x : X g.d) :
    dir S.V (0,true) x = S.d₀ (g.rest x) + S.decay (x 0).1*S.gapL (g.rest x) := by
  have hv := dir_axis S.smooth_V x (0,true)
  simp only [V,g.rest_fixed,g.a_move] at hv
  have h := (hasDerivAt_id' (0:ℝ)).const_add (x 0).1
  have he := (S.arm_deriv ((x 0).1+0)).comp (0:ℝ) h
  have hd := hv.unique (((h.mul_const _).const_add _).add (he.mul_const _))
  simpa only [add_zero,mul_one,one_mul] using hd

lemma entry_old (x : X g.d) (i j : g.Axis) :
    entry S.V x (g.oldAxis i) (g.oldAxis j) =
      g.Uentry S.η S.σ S.B S.κ (x 0).1 (g.rest x) i j +
        S.arm (x 0).1 * p2 S.gapL i j (g.rest x) := by
  have hv := entry_axis S.smooth_V x (g.oldAxis i) (g.oldAxis j)
  simp only [S.dir_old,g.rest_move,g.a_fixed] at hv
  exact hv.unique (((part_axis (part_smooth S.smooth_base j) _ i).add
    ((part_axis (part_smooth S.smooth_d₀ j) _ i).const_mul _)).add
    ((part_axis (part_smooth S.smooth_gap j) _ i).const_mul _))

lemma entry_old_a (x : X g.d) (i : g.Axis) :
    entry S.V x (g.oldAxis i) (0,true) = part S.d₀ i (g.rest x) +
      S.decay (x 0).1 * part S.gapL i (g.rest x) := by
  have hv := entry_axis S.smooth_V x (g.oldAxis i) (0,true)
  simp only [S.dir_a,g.rest_move,g.a_fixed] at hv
  exact hv.unique ((part_axis S.smooth_d₀ _ i).add ((part_axis S.smooth_gap _ i).const_mul _))

lemma entry_a_old (x : X g.d) (i : g.Axis) :
    entry S.V x (0,true) (g.oldAxis i) = part S.d₀ i (g.rest x) +
      S.decay (x 0).1 * part S.gapL i (g.rest x) := by
  have hv := entry_axis S.smooth_V x (0,true) (g.oldAxis i)
  simp only [S.dir_old,g.rest_fixed,g.a_move] at hv
  have h := (hasDerivAt_id' (0:ℝ)).const_add (x 0).1
  have he := (S.arm_deriv ((x 0).1+0)).comp (0:ℝ) h
  have hd := hv.unique (((h.mul_const _).const_add _).add (he.mul_const _))
  simpa only [add_zero,mul_one,one_mul] using hd

lemma entry_aa (x : X g.d) :
    entry S.V x (0,true) (0,true) =
      S.decay (x 0).1 * (-(1/S.ρ)) * S.gapL (g.rest x) := by
  have hv := entry_axis S.smooth_V x (0,true) (0,true)
  simp only [S.dir_a,g.rest_fixed,g.a_move] at hv
  have h := (hasDerivAt_id' (0:ℝ)).const_add (x 0).1
  have he := (S.decay_deriv ((x 0).1+0)).comp (0:ℝ) h
  have hd := hv.unique ((he.mul_const _).const_add _)
  simpa only [add_zero,mul_one] using hd

end Tight.FiniteLP.Mesh.Recipe
#print axioms Tight.FiniteLP.Mesh.Recipe.entry_old
#print axioms Tight.FiniteLP.Mesh.Recipe.entry_a_old
#print axioms Tight.FiniteLP.Mesh.Recipe.entry_aa
