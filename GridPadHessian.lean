import GridPadPath

noncomputable section
namespace Tight.Lift
open Real
open scoped ContDiff
variable {d : ℕ} (p : ListQ d)

lemma dir_first (K B : ℝ) (x : X d) (i : Axis d) :
    dir (firstPad p K B) i x = K * (exp (-(πq p x 0 / B)) * (radial i / B) +
      (radial i / B * (d - total (πq p x)) - πq p x 0 / B * weight p i)) := by
  apply (dir_axis (smooth_first p K B) x i).unique
  have hr := (dr p x i).div_const B
  have hw := (dw p x i).const_sub (d:ℝ)
  apply (((hr.neg.exp.const_sub 1).add (hr.mul hw)).const_mul K).congr_deriv
  simp only [Pi.neg_apply,zero_smul,add_zero]
  ring

def P₁entry (K B : ℝ) (w : W d) (i j : Axis d) : ℝ :=
  -(K * exp (-(w 0/B)) * (1/B)^2 * (radial i*radial j) +
    K * (radial i * weight p j + weight p i * radial j) * (1/B))

lemma entry_first (K B : ℝ) (x : X d) (i j : Axis d) :
    entry (firstPad p K B) x i j = P₁entry p K B (πq p x) i j := by
  have he := entry_axis (smooth_first p K B) x i j
  simp only [dir_first] at he
  apply he.unique
  have hr := (dr p x i).div_const B
  have hw := (dw p x i).const_sub (d:ℝ)
  apply (((hr.neg.exp.mul_const (radial j/B)).add
    ((hw.const_mul (radial j/B)).sub (hr.mul_const (weight p j)))).const_mul K).congr_deriv
  simp only [Pi.neg_apply,zero_smul,add_zero,P₁entry]
  ring

lemma dir_second (τ : ℝ) (x : X d) (i : Axis d) :
    dir (secondPad p τ) i x = τ * (exp (-(πq p x 0 + total (πq p x))) * speed p i +
      exp (-total (πq p x)) * weight p i) := by
  apply (dir_axis (smooth_second p τ) x i).unique
  have hw := dw p x i
  have ht := (dr p x i).add hw
  apply ((((ht.neg.exp.const_sub 1).const_add 1).add (hw.neg.exp.const_sub 1)).const_mul τ).congr_deriv
  simp only [Pi.neg_apply,zero_smul,add_zero,Pi.add_apply,speed_eq]
  ring

lemma entry_second (τ : ℝ) (x : X d) (i j : Axis d) :
    entry (secondPad p τ) x i j = P₂entry p τ (πq p x) i j := by
  have he := entry_axis (smooth_second p τ) x i j
  simp only [dir_second] at he
  apply he.unique
  have hw := dw p x i
  have ht := (dr p x i).add hw
  apply (((ht.neg.exp.mul_const (speed p j)).add
    (hw.neg.exp.mul_const (weight p j))).const_mul τ).congr_deriv
  simp only [Pi.neg_apply,zero_smul,add_zero,Pi.add_apply,P₂entry,speed_eq]
  ring

lemma first_nonpos {K B : ℝ} (hp : valid p) (hk : 0 ≤ K) (hb : 0 < B)
    (x : X d) (i j : Axis d) : entry (firstPad p K B) x i j ≤ 0 := by
  have hr (k : Axis d) : 0 ≤ radial k := by unfold radial; split <;> norm_num
  have hw (k : Axis d) : 0 ≤ weight p k := by
    unfold weight
    split
    · exact le_rfl
    split
    · exact (hp _).1.le
    exact sub_nonneg.mpr (hp _).2.le
  rw [entry_first,P₁entry]
  exact neg_nonpos.mpr (add_nonneg
    (mul_nonneg (by positivity) (mul_nonneg (hr i) (hr j)))
    (mul_nonneg (mul_nonneg hk (add_nonneg (mul_nonneg (hr i) (hw j))
      (mul_nonneg (hw i) (hr j)))) (by positivity)))

end Tight.Lift

namespace Tight.FiniteLP.Mesh
open Tight.Lift Tight.Balance
variable (g : Mesh)

lemma charge_match (q : ℚ) (K B : ℝ) (x : X g.d) (i j : g.Axis) :
    entry (firstPad (g.addPair q) K B) x (g.oldAxis i) (g.oldAxis j) =
      -g.charge K B ((x 0).1 + g.rest x none) i j := by
  rw [entry_first,P₁entry]
  rcases i with _ | ⟨i,b⟩ <;> rcases j with _ | ⟨j,c⟩ <;>
    simp [charge,radial,oldAxis,weight,πq,project,Lift.sparse,rest,axisWeight]

end Tight.FiniteLP.Mesh
#print axioms Tight.Lift.entry_second
#print axioms Tight.FiniteLP.Mesh.charge_match
