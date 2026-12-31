import PassScales

namespace Tight.FiniteLP
namespace Mesh
variable {g : Mesh}

def coordQ (X : g.Node) (i : g.Axis) : ℚ := ((X i).val:ℚ)/g.m
lemma coord_cast (X : g.Node) (i : g.Axis) : (coordQ X i:ℝ) = loc X i := by
  simp [coordQ,loc]

lemma m_q (g : Mesh) : (0:ℚ) < g.m := by exact_mod_cast (by have := g.hm; omega : 0 < g.m)

lemma coord_nn (X : g.Node) (i : g.Axis) : 0 ≤ coordQ X i := by unfold coordQ; positivity

lemma coord_sparse (X : g.Node) : coordQ X none ≤ g.L := by
  have h : (X none).val ≤ g.L*g.m := Nat.le_of_lt_succ (X none).isLt
  exact (div_le_iff₀ g.m_q).mpr (by exact_mod_cast h)

lemma coord_arm (X : g.Node) (j : Fin g.d) (b : Bool) : coordQ X (some (j,b)) ≤ 1 := by
  have h : (X (some (j,b))).val ≤ g.m := Nat.le_of_lt_succ (X _).isLt
  exact (div_le_one g.m_q).mpr (by exact_mod_cast h)

lemma coord_pair (X : g.Diag) (j : Fin g.d) (b : Bool) :
    coordQ X.val (some (j,b)) = coordQ X.val (some (j,true)) := by
  cases b
  · unfold coordQ
    rw [X.property j]
  rfl

lemma coord_feasible {X : g.Diag} (hc : g.candidate X) :
    coordQ X.val none ≤ 1 ∧ ∀ j b, coordQ X.val (some (j,b)) ≤ g.p j := by
  refine ⟨(div_le_one g.m_q).mpr (by exact_mod_cast hc.1),?_⟩
  intro j b
  rw [coord_pair,coordQ,div_le_iff₀ g.m_q,mul_comm (g.p j)]
  exact hc.2 j

end Mesh

namespace Stage
open Mesh
variable (s : Stage)

/-- The sparse part does not depend on the label T. -/
def bias (X : s.g.Node) (v : ℚ) (b : Bool) : ℚ :=
  if s.sparse v then s.ξ * coordQ X none * v
  else if s.dense v then coordQ X (some (s.idx v,b)) else 0

def y (X : s.g.Diag) (v : ℚ) : ℚ := s.bias X.val v true

def shift (v : ℚ) (o : Bool) := if s.sparse v ∧ o = true then s.ξ else 0

lemma diag_bias (X : s.g.Diag) (v : ℚ) (b : Bool) :
    s.bias X.val v b = s.y X v := by
  unfold y bias
  rw [coord_pair X _ b]

lemma bias_range (X : s.g.Node) {v : ℚ} (hv : 0 ≤ v) (b o : Bool) :
    0 ≤ s.bias X v b ∧ s.bias X v b + s.shift v o ≤ 1 := by
  by_cases hs : s.sparse v
  · have h := s.ξ_safe hv hs (coord_nn X none) (coord_sparse X)
    simp only [bias,shift,hs,if_true,true_and]
    exact ⟨h.1,add_le_of_le_sub_right (by
      split
      · linarith only [h.2]
      linarith only [h.2,s.ξ_pos])⟩
  simp only [bias,shift,hs,if_false,false_and,add_zero]
  split
  · exact ⟨coord_nn _ _,coord_arm _ _ _⟩
  exact ⟨le_rfl,zero_le_one⟩

lemma feasible_y {X : s.g.Diag} (hc : s.g.candidate X) {v : ℚ} (hv : 0 ≤ v) (hu : v ≤ 1) :
    0 ≤ s.y X v ∧ s.y X v ≤ v := by
  refine ⟨(s.bias_range _ hv true false).1,?_⟩
  unfold y bias
  split
  · exact mul_le_of_le_one_left hv
      (mul_le_one₀ s.ξ_le (coord_nn _ _) (coord_feasible hc).1)
  split
  · rename_i hd
    exact ((coord_feasible hc).2 _ _).trans (s.bounds hd hu).1
  exact hv

lemma bias_scaled (X : s.g.Node) {v : ℚ} (hv : 0 ≤ v) (hu : v ≤ 1) (b : Bool) :
    s.bias X v b ≤ (s.g.Kpass-1)*v := by
  have hn := s.g.L_pos.le.trans s.g.Kpass_L
  unfold bias
  split
  · exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (coord_nn _ _) s.ξ_le).trans
        ((coord_sparse X).trans s.g.Kpass_L)) hv
  split
  · rename_i hd
    exact (coord_arm _ _ _).trans ((s.g.Kpass_dense _).trans
      (mul_le_mul_of_nonneg_left (s.bounds hd hu).1 hn))
  exact mul_nonneg hn hv

lemma corner_bias (v : ℚ) (b : Bool) :
    s.bias s.g.corner v b = if s.dense v ∧ b = true then 1 else 0 := by
  by_cases hs : s.sparse v
  · simp [bias,hs,s.exclusive hs,coordQ,corner]
  cases b <;> simp [bias,hs,coordQ,corner,cap,s.g.m_q.ne']

end Stage
end Tight.FiniteLP
#print axioms Tight.FiniteLP.Stage.bias_range
#print axioms Tight.FiniteLP.Stage.feasible_y
#print axioms Tight.FiniteLP.Stage.corner_bias
