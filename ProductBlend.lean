import ProductRows

/-! Marginalizing the independent dense labels in §7.2. All probabilities are rational.
The comparator bit o is used only to prove the LP inequalities. -/
namespace Tight.FiniteLP
open Mesh

lemma Mesh.coord_delta {g : Mesh} {X : g.Node} {i : g.Axis} (he : g.edge X i) (j : g.Axis) :
    coordQ (g.step X i) j - coordQ X j = if j = i then 1/(g.m:ℚ) else 0 := by
  by_cases hj : j = i
  · subst j
    rw [coordQ,coordQ,step_at he,Nat.cast_add,Nat.cast_one,if_pos rfl]
    ring
  simp [coordQ,step_off hj,hj]

namespace Stage
variable (s : Stage)

def label (v : ℚ) (o : Bool) := if s.dense v ∧ o = true then s.keep v else 0

def blend (X : s.g.Node) (v : ℚ) (o : Bool) :=
  s.label v o * s.bias X v true + (1-s.label v o) * s.bias X v false

def rate (v : ℚ) (o : Bool) : s.g.Axis → ℚ
  | none => if s.sparse v then s.ξ*v else 0
  | some (j,b) => if s.dense v ∧ s.idx v = j then
      (if b then s.label v o else 1-s.label v o) else 0

variable {v : ℚ}
lemma label_range (hu : v ≤ 1) (o : Bool) :
    0 ≤ s.label v o ∧ s.label v o ≤ 1 := by
  unfold label
  split
  · rename_i h
    exact ⟨s.q_range.1.le.trans (s.keep_bounds h.1 hu).1,(s.keep_bounds h.1 hu).2⟩
  exact ⟨le_rfl,zero_le_one⟩

lemma shift_nn (v : ℚ) (o : Bool) : 0 ≤ s.shift v o := by
  unfold shift
  split
  · exact s.ξ_pos.le
  exact le_rfl

lemma rate_nn (hv : 0 ≤ v) (hu : v ≤ 1) (o : Bool) (i : s.g.Axis) :
    0 ≤ s.rate v o i := by
  rcases i with _ | ⟨j,b⟩
  · simp only [rate]
    split
    · exact mul_nonneg s.ξ_pos.le hv
    exact le_rfl
  simp only [rate]
  split
  · cases b
    · exact sub_nonneg.mpr (s.label_range hu o).2
    exact (s.label_range hu o).1
  exact le_rfl

lemma blend_range (hv : 0 ≤ v) (hu : v ≤ 1) (o : Bool) (X : s.g.Node) :
    0 ≤ s.blend X v o ∧ s.blend X v o + s.shift v o ≤ 1 := by
  obtain ⟨ht,ht'⟩ := s.bias_range X hv true o
  obtain ⟨hf,hf'⟩ := s.bias_range X hv false o
  obtain ⟨hp,hq⟩ := s.label_range hu o
  have hn := sub_nonneg.mpr hq
  unfold blend
  exact ⟨add_nonneg (mul_nonneg hp ht) (mul_nonneg hn hf),by
    linarith only [mul_le_mul_of_nonneg_left ht' hp,mul_le_mul_of_nonneg_left hf' hn]⟩

lemma blend_diag (X : s.g.Diag) (v : ℚ) (o : Bool) :
    s.blend X.val v o = s.y X v := by
  rw [blend,diag_bias,diag_bias]
  ring

lemma blend_jump {X : s.g.Node} {i : s.g.Axis} (he : s.g.edge X i) (v : ℚ) (o : Bool) :
    s.blend (s.g.step X i) v o - s.blend X v o = 1/(s.g.m:ℚ) * s.rate v o i := by
  by_cases hs : s.sparse v
  · have eh := coord_delta he none
    rw [sub_eq_iff_eq_add] at eh
    simp only [blend,bias,hs,if_true,eh]
    rcases i with _ | ⟨j,b⟩ <;> simp [rate,hs,s.exclusive hs] <;> ring
  by_cases hd : s.dense v
  · have et := coord_delta he (some (s.idx v,true))
    have ef := coord_delta he (some (s.idx v,false))
    rw [sub_eq_iff_eq_add] at et ef
    simp only [blend,bias,hs,hd,if_false,if_true,et,ef]
    rcases i with _ | ⟨j,_ | _⟩
    · simp [rate,hs]
    all_goals
      by_cases hj : s.idx v = j <;> simp [rate,hd,hj] <;> ring
  rcases i with _ | ⟨j,b⟩ <;> simp [blend,bias,hs,hd,rate]

end Stage
end Tight.FiniteLP
#print axioms Tight.FiniteLP.Stage.blend_range
#print axioms Tight.FiniteLP.Stage.blend_jump
