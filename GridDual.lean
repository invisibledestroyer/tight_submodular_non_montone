import GridSolve

/-! 将第 3 节的有理对偶直接实例化在 Compare 的行接口中。 -/
namespace Tight.FiniteLP.Mesh
open Tight.Compare
variable (g : Mesh)

def B : ℚ := 1 + ∑ r, g.mult r

lemma one_le_B : 1 ≤ g.B :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun r _ => g.mult_nonneg r)

noncomputable def weights : Compare.Dual g.Diag g.Dense g.Normal where
  pos j := g.mult (.inr (.inl (j,true)))
  neg j := g.mult (.inr (.inl (j,false)))
  sparse x := g.mult (.inr (.inr (.inl x)))
  last := g.mult (.inr (.inr (.inr ())))
  normal n := g.mult (.inl n)
  pos_nn j := by exact_mod_cast g.mult_nonneg _
  neg_nn j := by exact_mod_cast g.mult_nonneg _
  sparse_nn x := by exact_mod_cast g.mult_nonneg _
  last_nn := by exact_mod_cast g.mult_nonneg _
  normal_nn n := by exact_mod_cast g.mult_nonneg _

lemma weights_budget : budget g.weights = (g.B : ℝ) := by
  simp only [B,Rat.cast_add,Rat.cast_one,Rat.cast_sum,budget,weights,
    Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_unique]
  <;> ring

variable {I : Type} (y : g.Var → ℝ) (x o : I → ℝ)
  (a : g.Dense → I → ℝ) (m : g.Diag → I → ℝ) (π : I → ℝ)

noncomputable def rows : Compare.Grid I g.Diag g.Dense g.Normal where
  x := x
  o := o
  p j := g.p j.2
  g := a
  m := m
  π := π
  sPlus j := ev (g.s j.1 (some (j.2,true))) y
  sMinus j := ev (g.s j.1 (some (j.2,false))) y
  sb v := ev (g.s v none) y
  diff v := ev (g.D v.val) y
  top := ev (g.D g.last) y
  ordinary n := ev (g.normal n) y
  t := y g.obj
  witness := y g.wit

lemma rows_identity :
    identityAt (g.rows y x o a m π) g.weights (g.alpha : ℝ) := by
  unfold identityAt
  change y g.obj - (g.alpha : ℝ) * y g.wit = _
  rw [g.identity]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_unique,
    row,special,balance,rows,weights,bal,ev_sub,ev_smul,ev_neg,Rat.cast_sub,Rat.cast_one]
  <;> ring

lemma rows_bound {e : ℝ} (he : 0 ≤ e) (hn : ∀ n, -e ≤ ev (g.normal n) y) :
    (g.alpha : ℝ) * y g.wit ≤ y g.obj - special (g.rows y x o a m π) g.weights + g.B * e := by
  rw [← g.weights_budget]
  exact dual_bound _ _ (g.rows_identity y x o a m π) he hn

end Tight.FiniteLP.Mesh

#print axioms Tight.FiniteLP.Mesh.rows_identity
#print axioms Tight.FiniteLP.Mesh.rows_bound
