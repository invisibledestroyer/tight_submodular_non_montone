import FiniteGrid

/-! 第 8 节，网格上逐边到全序区间的比较，无需对不可比点的斜率作任何假定。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
variable {g : Mesh} {x z : g.Node} {i : g.Axis}

lemma step_at (h : g.edge x i) : (g.step x i i).val = (x i).val + 1 := by
  simp [step,min_eq_left (Nat.succ_le_of_lt h)]

lemma step_off {j : g.Axis} (h : j ≠ i) : g.step x i j = x j := by simp [step,h]

lemma prev_at : (g.prev x i i).val = (x i).val - 1 := by simp [prev]

lemma prev_off {j : g.Axis} (h : j ≠ i) : g.prev x i j = x j := by simp [prev,h]

lemma lt_step (he : g.edge x i) : x < g.step x i := by
  apply lt_of_le_not_ge
  · intro j
    by_cases hj : j = i
    · subst j
      exact Fin.le_def.mpr (by rw [step_at he]; omega)
    rw [step_off hj]
  intro h
  have := Fin.le_def.mp (h i)
  rw [step_at he] at this
  omega

lemma edge_of_lt (h : x i < z i) : g.edge x i :=
  Nat.lt_of_lt_of_le (Fin.lt_def.mp h) (Nat.le_of_lt_succ (z i).isLt)

lemma step_le (h : x ≤ z) (hi : x i < z i) : g.step x i ≤ z := by
  intro j
  by_cases hj : j = i
  · subst j
    exact Fin.le_def.mpr (by rw [step_at (edge_of_lt hi)]; exact Nat.succ_le_of_lt hi)
  rw [step_off hj]
  exact h j

lemma edge_of_le (h : x ≤ z) (he : g.edge z i) : g.edge x i :=
  lt_of_le_of_lt (Fin.le_def.mp (h i)) he

lemma le_prev (h : x ≤ z) (hi : x i < z i) : x ≤ g.prev z i := by
  intro j
  by_cases hj : j = i
  · subst j
    apply Fin.le_def.mpr
    rw [prev_at]
    have := Fin.lt_def.mp hi
    omega
  rw [prev_off hj]
  exact h j

lemma prev_le : g.prev x i ≤ x := by
  intro j
  by_cases hj : j = i
  · subst j
    exact Fin.le_def.mpr (by rw [prev_at]; exact Nat.sub_le _ _)
  rw [prev_off hj]

lemma edge_prev (h : 0 < (x i).val) : g.edge (g.prev x i) i := by
  unfold edge
  rw [prev_at]
  have := (x i).isLt
  omega

lemma step_prev (h : 0 < (x i).val) : g.step (g.prev x i) i = x := by
  funext j
  by_cases hj : j = i
  · subst j
    apply Fin.ext
    rw [step_at (edge_prev h),prev_at]
    omega
  rw [step_off hj,prev_off hj]

def size (x : g.Node) := ∑ i, (x i).val

lemma size_strict {y : g.Node} (h : x < y) : size x < size y := by
  obtain ⟨j,hj⟩ := not_forall.mp (show ¬ ∀ j, y j ≤ x j from h.not_ge)
  exact Finset.sum_lt_sum (fun i _ => Fin.le_def.mp (h.le i))
    ⟨j,Finset.mem_univ _,Fin.lt_def.mp (lt_of_not_ge hj)⟩

lemma along {x : g.Node} (F : g.Node → ℝ) (h : x ≤ z)
    (he : ∀ y, x ≤ y → ∀ i, g.edge y i → g.step y i ≤ z → F (g.step y i) ≤ F y) :
    F z ≤ F x := by
  by_cases e : z ≤ x
  · rw [le_antisymm h e]
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ j, z j ≤ x j from e)
  have ha := edge_of_lt (lt_of_not_ge hi)
  have hb := step_le h (lt_of_not_ge hi)
  have hc := lt_step ha
  exact (along F hb (fun y hy => he y (hc.le.trans hy))).trans (he x le_rfl i ha hb)
termination_by size z - size x
decreasing_by
  have hs := size_strict hc
  have ht : size (g.step x i) ≤ size z := Finset.sum_le_sum fun j _ => Fin.le_def.mp (hb j)
  omega

variable {y : g.Var → ℝ}
namespace Feas
variable (h : g.Feas y)
include h

lemma nonneg (a : Bool) (x : g.Node) : 0 ≤ ev (g.U a x) y :=
  h.2 (.inl (.inl (a,x)))

lemma dr (a : Bool) (h1 : x ≤ z) (h2 : g.edge z i) :
    ev (g.slope a z i) y ≤ ev (g.slope a x i) y := by
  apply along (fun v => ev (g.slope a v i) y) h1
  intro v _ j hj hz
  have e := edge_of_le hz h2
  have e' := edge_of_le (lt_step hj).le e
  have l := h.2 (.inl (.inr (.inl (a,v,i,j))))
  simpa only [row,normal,if_pos (And.intro e' (And.intro hj e)),ev_sub,sub_nonneg] using l

lemma decrease (h1 : x ≤ z) : ev (g.D z) y ≤ ev (g.D x) y := by
  apply along (fun v => ev (g.D v) y) h1
  intro v _ j hj _
  have l := h.2 (.inl (.inr (.inr (.inl (v,j)))))
  simpa only [row,normal,if_pos hj,ev_sub,sub_nonneg] using l

lemma diff_nonneg (x : g.Node) : 0 ≤ ev (g.D x) y :=
  (show 0 ≤ ev (g.D g.last) y from h.2 (.inr (.inr (.inr ())))).trans
    (h.decrease (fun j => Fin.le_last (x j)))

lemma lower {v : g.Diag} (hv : g.edge v.val i) :
    ev (g.slope false v.val i) y ≤ ev (g.s v i) y := by
  have l := h.2 (.inl (.inr (.inr (.inr (.inl (v,i,true))))))
  simpa only [row,normal,if_pos hv,ev_sub,sub_nonneg] using l

lemma upper {v : g.Diag} (hv : 0 < (v.val i).val) :
    ev (g.s v i) y ≤ ev (g.slope false (g.prev v.val i) i) y := by
  have l := h.2 (.inl (.inr (.inr (.inr (.inl (v,i,false))))))
  simpa only [row,normal,if_pos hv,ev_sub,sub_nonneg] using l

lemma sparse_bound (v : g.Diag) : ev (g.D v.val) y ≤ ev (g.s v none) y :=
  by simpa only [row,ev_sub,sub_nonneg] using h.2 (.inr (.inr (.inl v)))

lemma balance (v : g.Diag) (j : Fin g.d) :
    (1 - (g.p j : ℝ)) * ev (g.s v (some (j,true))) y =
    (g.p j : ℝ) * ev (g.s v (some (j,false))) y := by
  have l : 0 ≤ ev (g.bal (v,j)) y := h.2 (.inr (.inl ((v,j),true)))
  have u : 0 ≤ ev (-g.bal (v,j)) y := h.2 (.inr (.inl ((v,j),false)))
  rw [ev_neg,neg_nonneg] at u
  simpa [bal,sub_eq_zero] using le_antisymm u l

lemma score {v : g.Diag} (hv : g.candidate v) : ev (g.U false v.val) y ≤ y g.obj := by
  have l := h.2 (.inl (.inr (.inr (.inr (.inr v)))))
  simpa only [row,normal,if_pos hv,ev_sub,ev_unit,sub_nonneg] using l

lemma s_mono {v w : g.Diag} (hvw : v.val ≤ w.val) (hi : v.val i < w.val i) :
    ev (g.s w i) y ≤ ev (g.s v i) y := by
  have hp : 0 < (w.val i).val := Nat.zero_lt_of_lt hi
  exact (h.upper hp).trans ((h.dr false (le_prev hvw hi) (edge_prev hp)).trans
    (h.lower (edge_of_lt hi)))

/-- (8.9) 的逐格版本。中间的 A 可以不在对角线上。 -/
lemma bracket {p v n : g.Diag} {a : g.Node}
    (hpv : p.val ≤ v.val) (hvn : v.val ≤ n.val) (hpi : p.val i < v.val i)
    (hni : v.val i < n.val i) (hpa : p.val ≤ a) (han : a ≤ n.val) (hai : a i < n.val i) :
    |ev (g.slope false a i) y - ev (g.s v i) y| ≤ ev (g.s p i) y - ev (g.s n i) y := by
  have hp : 0 < (n.val i).val := Nat.zero_lt_of_lt hai
  have hlo := (h.upper hp).trans (h.dr false (le_prev han hai) (edge_prev hp))
  have hhi := (h.dr false hpa (edge_of_lt hai)).trans (h.lower (edge_of_lt hpi))
  have left := h.s_mono hpv hpi
  have right := h.s_mono hvn hni
  exact abs_le.mpr ⟨by linarith only [hlo,left],by linarith only [hhi,right]⟩

end Feas
end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Feas.dr
#print axioms Tight.FiniteLP.Mesh.Feas.diff_nonneg
