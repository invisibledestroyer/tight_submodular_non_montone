import GridSlopes

/-! 单坐标线段上的端点和平均斜率估计。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
variable {g : Mesh} {x z : g.Node} {i : g.Axis} {y : g.Var → ℝ}

def Slice (i : g.Axis) (x z : g.Node) : Prop := ∀ j, j ≠ i → x j = z j

lemma slice_sum {F : g.Node → ℝ} {r : ℝ} (h : x ≤ z) (e : Slice i x z)
    (hs : ∀ a, x ≤ a → a ≤ z → a i < z i → r ≤ F (g.step a i) - F a) :
    ((z i).val - ((x i).val : ℝ)) * r ≤ F z - F x := by
  have h' : ((z i).val : ℝ) * r - F z ≤ (x i).val * r - F x := by
    apply along (fun v => (v i).val * r - F v) h
    intro a ha j hj hz
    have hi : a j < z j := lt_of_lt_of_le
      (Fin.lt_def.mpr (by rw [step_at hj]; omega) : a j < g.step a j j) (hz j)
    have he : j = i := by
      by_contra ne
      have bad := lt_of_le_of_lt (ha j) hi
      rw [e j ne] at bad
      exact (lt_irrefl _) bad
    subst j
    have he := hs a ha ((lt_step hj).le.trans hz) hi
    rw [step_at hj,Nat.cast_add,Nat.cast_one]
    linarith only [he]
  linarith only [h']

lemma ev_slope (a : Bool) (x : g.Node) (i : g.Axis) (y : g.Var → ℝ) :
    ev (g.slope a x i) y = g.m * (ev (g.U a (g.step x i)) y - ev (g.U a x) y) := by
  simp only [slope,ev_smul,ev_sub,Rat.cast_natCast]

def toZero (x : g.Node) (i : g.Axis) := Function.update x i 0
def toCap (x : g.Node) (i : g.Axis) := Function.update x i (Fin.last _)

lemma toZero_le : toZero x i ≤ x := by
  intro j
  by_cases hj : j = i
  · subst j
    simp [toZero]
  simp [toZero,hj]

lemma le_toCap : x ≤ toCap x i := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa [toCap] using Fin.le_last (x i)
  simp [toCap,hj]

namespace Feas
variable (h : g.Feas y)
include h

lemma backward (a : Bool) (hx : 0 < (x i).val) :
    (x i).val * ev (g.slope a (g.prev x i) i) y ≤ g.m * ev (g.U a x) y := by
  have hs := slice_sum (F := fun v => g.m * ev (g.U a v) y)
    (r := ev (g.slope a (g.prev x i) i) y) (x := toZero x i) (z := x) toZero_le
    (show Slice i (toZero x i) x from fun j hj => by simp [toZero,hj])
    (by
      intro v _ hv hi
      rw [← mul_sub,← ev_slope]
      exact h.dr a (le_prev hv hi) (edge_prev hx))
  simp only [toZero,Function.update_self,Fin.val_zero,Nat.cast_zero,sub_zero] at hs
  exact hs.trans (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (h.nonneg _ _)))

lemma forward (a : Bool) (hx : g.edge x i) :
    -(g.m * ev (g.U a x) y) ≤ ((g.cap i : ℝ) - (x i).val) * ev (g.slope a x i) y := by
  have hs := slice_sum (F := fun v => -(g.m * ev (g.U a v) y))
    (r := -ev (g.slope a x i) y) (x := x) (z := toCap x i) le_toCap
    (show Slice i x (toCap x i) from fun j hj => by simp [toCap,hj])
    (by
      intro v hv _ hi
      have hh := h.dr a hv (edge_of_lt hi)
      rw [ev_slope a v] at hh
      linarith only [hh])
  have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) g.m) (h.nonneg a (toCap x i))
  simp only [toCap,Function.update_self,Fin.val_last] at hs hh
  linarith only [hs,hh]

lemma diag_upper {v : g.Diag} (hx : 0 < (v.val i).val) :
    (v.val i).val * ev (g.s v i) y ≤ g.m * ev (g.U false v.val) y :=
  (mul_le_mul_of_nonneg_left (h.upper hx) (Nat.cast_nonneg _)).trans (h.backward false hx)

lemma diag_lower {v : g.Diag} (hx : g.edge v.val i) :
    -(g.m * ev (g.U false v.val) y) ≤
      ((g.cap i : ℝ) - (v.val i).val) * ev (g.s v i) y :=
  (h.forward false hx).trans (mul_le_mul_of_nonneg_left (h.lower hx)
    (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.le_of_lt hx))))

lemma diff_bound {v : g.Diag} (hx : 0 < (v.val none).val) (hz : v.val ≤ z) :
    ev (g.D z) y ≤ g.m * ev (g.U false v.val) y / (v.val none).val := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr hx : (0:ℝ) < _)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left ((h.decrease hz).trans (h.sparse_bound v))
    (Nat.cast_nonneg _)).trans (h.diag_upper hx)

end Feas
end Tight.FiniteLP.Mesh

#print axioms Tight.FiniteLP.Mesh.Feas.bracket
#print axioms Tight.FiniteLP.Mesh.Feas.diff_bound
#print axioms Tight.FiniteLP.Mesh.Feas.diag_lower
