import GridDefect

noncomputable section
namespace Tight.FiniteLP.Mesh
open Tight.Lift Tight.Balance Tight.Saturation
open scoped ContDiff
variable (g : Mesh)

def density (t : ℝ) : W g.d := Fin.cons t (fun j => (g.p j:ℝ))
def proj := πq (g.addPair 0)
def point (t : ℝ) := diagonal Lift.sparse (g.density t)

@[simp] lemma density_zero (t : ℝ) : g.density t 0 = t := by simp [density]
@[simp] lemma density_succ (t : ℝ) (j : Fin g.d) : g.density t j.succ = (g.p j:ℝ) :=
  by simp [density]

lemma density_cast (q : ℚ) : g.density (q:ℝ) = Lift.rates (g.addPair q) := by
  funext i
  cases i using Fin.cases <;> simp

lemma density_smooth : ContDiff ℝ ∞ g.density := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases
  · simp only [density_zero]; exact contDiff_id
  simp only [density_succ]; exact contDiff_const

lemma project_independent (t : ℝ) : project Lift.sparse (g.density t) = g.proj := by
  funext x i
  cases i using Fin.cases <;> simp [proj,πq,project,Lift.sparse]

lemma proj_eq (q : ℚ) : πq (g.addPair q) = g.proj := by
  rw [πq,← g.density_cast,g.project_independent]

@[simp] lemma proj_zero (x : X g.d) : g.proj x 0 = (x 0).1 + (x 0).2 := by
  simp [proj,πq,project,Lift.sparse]

lemma proj_succ (x : X g.d) (j : Fin g.d) :
    g.proj x j.succ = g.p j * (x j.succ).1 + (1-(g.p j:ℝ)) * (x j.succ).2 := by
  simp [proj,πq,project,Lift.sparse]

lemma proj_range {q : ℚ} {x : X g.d} (hx : box (g.addPair q) x) :
    0 ≤ g.proj x 0 ∧ ∀ j : Fin g.d, 0 ≤ g.proj x j.succ ∧ g.proj x j.succ ≤ 1 := by
  refine ⟨by rw [proj_zero]; exact add_nonneg (hx 0).1 (hx 0).2.2.1,?_⟩
  intro j
  rw [proj_succ]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hx j.succ
  rw [if_neg j.succ_ne_zero] at h₄
  have hp : (0:ℝ) ≤ g.p j := by exact_mod_cast (g.hp j).1.le
  have hm := sub_nonneg.mpr (g.plt j).le
  exact ⟨add_nonneg (mul_nonneg hp h₁) (mul_nonneg hm h₃),by
    linarith only [mul_le_of_le_one_right hp h₂,mul_le_of_le_one_right hm h₄]⟩

lemma point_zero (t : ℝ) (w : W g.d) :
    (g.point t w 0).1 = t*w 0 ∧ (g.point t w 0).2 = (1-t)*w 0 := by
  simp [point,diagonal,Lift.sparse]

lemma rest_point (t : ℝ) (w : W g.d) : g.rest (g.point t w) = dup (g.offset t w) := by
  funext i
  rcases i with _|⟨j,_|_⟩ <;> simp [rest,point,diagonal,Lift.sparse,dup,offset]

namespace Recipe
variable {g} (S : Recipe g)

def corr (t : ℝ) := correction (g.density t) S.V

lemma corr_cast (q : ℚ) (c₂ c₃ : ℝ) : S.corr q = (S.data q c₂ c₃).corr := by
  rw [corr,g.density_cast]
  rfl

lemma joint_corr : ContDiff ℝ ∞ (fun z : ℝ × X g.d => S.corr z.1 z.2) :=
  (correction_smooth S.V S.smooth_V).comp
    ((g.density_smooth.comp contDiff_fst).prodMk contDiff_snd)

lemma smooth_corr (t : ℝ) : ContDiff ℝ ∞ (S.corr t) :=
  S.joint_corr.comp (contDiff_const.prodMk contDiff_id)

def errorAt (t : ℝ) (w : W g.d) (i : Index g.d) :=
  defect Lift.sparse (g.density t) S.V w i

lemma sparse_error (t : ℝ) (w : W g.d) :
    S.errorAt t w 0 = dir S.V (0,true) (g.point t w) - dir S.V (g.oldAxis none) (g.point t w) := by
  rw [errorAt,defect_formula _ _ S.smooth_V]
  rfl

lemma dense_error (t : ℝ) (w : W g.d) (j : Fin g.d) :
    S.errorAt t w j.succ =
      (1-(g.p j:ℝ))*dir S.V (g.oldAxis (some (j,true))) (g.point t w) -
        g.p j*dir S.V (g.oldAxis (some (j,false))) (g.point t w) := by
  rw [errorAt,defect_formula _ _ S.smooth_V]
  simp [Lift.sparse,point,oldAxis]

lemma corr_sum (t : ℝ) (x : X g.d) : S.corr t x =
    ((x 0).1-t*g.proj x 0)*S.errorAt t (g.proj x) 0 +
    ∑ j : Fin g.d, ((x j.succ).1 - (x j.succ).2) * S.errorAt t (g.proj x) j.succ := by
  rw [corr,correction,Fin.sum_univ_succ,g.project_independent]
  simp [errorAt,coefficient,Lift.sparse,proj_zero]

end Recipe
end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Recipe.joint_corr
#print axioms Tight.FiniteLP.Mesh.Recipe.corr_sum
