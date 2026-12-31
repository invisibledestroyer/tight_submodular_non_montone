import DetRoundStage
import DetValues

/-! Product of a dense finite law and independent sparse colors.
The programs use only the dense list. The representation by underlying
random variables is needed solely for the proof of association. -/
namespace Tight.FiniteLP.Stage
open Tight.DetRound Tight.Sampling Tight.LocalMoves Tight.Exec Finset
variable {n : ℕ} {A : Type} [Fintype A] (s : Stage) (u : Point (Fin n))
    (d : DenseList s u A) (a : State (Fin n) (s.Color n)) (X : s.g.Diag)

abbrev Joint (n : ℕ) (A : Type) := A × Finset (s.Color n)

def jointMass (o : s.Joint n A) : ℚ := d.prob X o.1 * s.openMass X o.2

def jointSet (o : s.Joint n A) : Finset (Fin n) :=
  d.set X o.1 ∪ a.W.filter (fun i => a.c i ∈ o.2)

lemma joint_nn (o : s.Joint n A) : 0 ≤ s.jointMass u d X o :=
  mul_nonneg (d.nn _ _) (by exact_mod_cast (s.mass_prob X).1 o.2)

lemma joint_total : ∑ o, s.jointMass u d X o = 1 := by
  have ht : ∑ O : Finset (s.Color n), s.openMass X O = 1 := by
    exact_mod_cast (s.mass_prob (n := n) X).2
  simp only [Fintype.sum_prod_type,jointMass,← mul_sum,ht,mul_one,d.total]

lemma joint_assoc (h : Associated (fun j => (d.prob X j:ℝ)) (d.set X)) :
    Associated (fun o => (s.jointMass u d X o:ℝ)) (s.jointSet u d a X) := by
  have hμ : Associated (fun O : Finset (s.Color n) => (s.openMass X O:ℝ)) id := by
    simp_rw [s.mass_eq]
    exact independent (s.fullColors n).1 (fun _ => s.color_range X)
  let g := fun y : Finset (Fin n) × Finset (s.Color n) =>
    y.1 ∪ a.W.filter (fun i => a.c i ∈ y.2)
  have hg : Monotone g := by
    intro x y h
    apply union_subset_union h.1
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,h.2 (mem_filter.mp hi).2⟩
  have hp := (h.prod hμ (fun j => by exact_mod_cast d.nn X j) (s.mass_prob X).1).map hg
  simpa only [jointMass,jointSet,Rat.cast_mul,g,id_eq] using hp

lemma joint_dense {i : Fin n} (hi : i ∉ a.W) :
    margQ (s.jointMass u d X) (s.jointSet u d a X) i = margQ (d.prob X) (d.set X) i := by
  have ht : ∑ O : Finset (s.Color n), s.openMass X O = 1 := by
    exact_mod_cast (s.mass_prob (n := n) X).2
  rw [margQ,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  by_cases hj : i ∈ d.set X j <;> simp [jointMass,jointSet,hi,hj,← mul_sum,ht]

lemma joint_sparse (hw : a.W ⊆ s.sparseSet u) {i : Fin n} (hi : i ∈ a.W) :
    margQ (s.jointMass u d X) (s.jointSet u d a X) i = s.colorProb X := by
  have hd (j) : i ∉ d.set X j := fun hi' =>
    s.exclusive (mem_filter.mp (hw hi)).2 (d.dense X j i hi')
  have he : (∑ O : Finset (s.Color n), if a.c i ∈ O then s.openMass X O else 0) =
      s.colorProb X := by
    have h := marginal_mean (s.fullColors n) (fun _ => (s.colorProb X:ℝ)) (a.c i)
    apply Rat.cast_injective (α := ℝ)
    simpa only [Rat.cast_sum,apply_ite Rat.cast,Rat.cast_zero,s.mass_eq,Compare.marginal,id_eq] using h
  have hy (j : A) :
      (∑ O, if i ∈ s.jointSet u d a X (j,O) then s.jointMass u d X (j,O) else 0) =
        d.prob X j * s.colorProb X := by
    rw [← he,mul_sum]
    simp [jointSet,jointMass,hd,hi,mul_ite]
  rw [margQ,Fintype.sum_prod_type]
  simp only [hy,← sum_mul,d.total,one_mul]

lemma color_feasible (hx : s.g.candidate X) : s.colorProb X ≤ 1/(s.M:ℚ) := by
  apply div_le_div_of_nonneg_right _ s.Mq.le
  have h := mul_le_of_le_one_right s.q_range.1.le (Mesh.coord_feasible hx).1
  unfold colorTime
  unfold q at *
  linarith only [h]

variable (c : Coupled s u A)

lemma joint_marginal (hw : a.W ⊆ s.sparseSet u) (hx : s.g.candidate X) (i : Fin n) :
    margQ (s.jointMass u (s.listDet u c) X) (s.jointSet u (s.listDet u c) a X) i ≤
      s.packedRate u a.W i := by
  by_cases hi : i ∈ a.W
  · rw [s.joint_sparse u _ a X hw hi,packedRate,if_neg (s.exclusive (mem_filter.mp (hw hi)).2),
      if_pos hi]
    exact s.color_feasible X hx
  rw [s.joint_dense u _ a X hi,packedRate,if_neg hi]
  by_cases hd : s.dense (u.x i)
  · rw [if_pos hd]
    apply (Rat.cast_le (K := ℝ)).mp
    rw [marg_cast]
    change Compare.marginal (fun j => (c.w j:ℝ)) (s.denseAt u c ∅ X.val) i ≤ _
    rw [s.denseAt_mean u c ∅ _ _ hd,nodeRate,if_pos hd]
    exact Rat.cast_le.mpr (s.denseRate_feasible _ ((Mesh.coord_feasible hx).2 _ _))
  have hn (j : A) : i ∉ (s.listDet u c).set X j :=
    fun h => hd ((s.listDet u c).dense _ _ _ h)
  simp [margQ,hd,hn]

def DenseAssociated : Prop :=
  Associated (fun j => (c.w j:ℝ)) (c.Y (s.nodeRate u ∅ X.val))

lemma coupled_assoc (ha : s.DenseAssociated u X c) :
    Associated (fun o => (s.jointMass u (s.listDet u c) X o:ℝ))
      (s.jointSet u (s.listDet u c) a X) := by
  apply s.joint_assoc
  exact ha.map (g := fun U => U.filter (fun i => s.dense (u.x i))) (by
    intro U V h i hi
    exact mem_filter.mpr ⟨h (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)

lemma joint_value (f : Finset (Fin n) → ℝ) :
    (∑ o, (s.jointMass u (s.listDet u c) X o:ℝ) * f (s.jointSet u (s.listDet u c) a X o)) =
      s.along u (s.listDet u c) f a X (Mesh.coordQ X.val none) := by
  rw [← s.node_diag u c a ∅ f X,s.nodeVal_sum u c a ∅ f (Y := X) rfl]
  simp only [Fintype.sum_prod_type,jointMass,jointSet,listDet,LocalBound.sample,
    Rat.cast_mul,mul_assoc,mul_sum]

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.coupled_assoc
#print axioms Tight.FiniteLP.Stage.joint_marginal
#print axioms Tight.FiniteLP.Stage.joint_value
