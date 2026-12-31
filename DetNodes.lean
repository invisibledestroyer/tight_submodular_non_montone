import DetTests
import DetCurve
import DenseArmNode

/-! The common dense sample space used by the two grid functions.
Only the finite set of grid levels and the boosted levels is prescribed.
Association is needed by rounding, not by these row estimates. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Mesh Tight.Compare Tight.Sampling Tight.LocalBound Tight.LocalMoves
variable {n : ℕ} {A : Type} [Fintype A] (s : Stage) (u : Point (Fin n))

structure Coupled (s : Stage) {n : ℕ} (u : Point (Fin n)) (A : Type) [Fintype A] where
  w : A → ℚ
  Y : (Fin n → ℝ) → A → Finset (Fin n)
  nonneg : ∀ j, 0 ≤ w j
  total : ∑ j, w j = 1
  nested : ArmNested (s.nodeAllowed u) Y
  mean : ∀ x, s.nodeAllowed u x → ∀ i, marginal (fun j => (w j:ℝ)) (Y x) i = x i
  approx : ∀ x, s.nodeAllowed u x → s.ArmApprox (fun j => (w j:ℝ)) Y x

variable (c : Coupled s u A) (a : State (Fin n) (s.Color n))
    (T : Finset (Fin n)) (f : Finset (Fin n) → ℝ)

def rNode (X : s.g.Node) : ℚ := (s.η+s.q*coordQ X none)/s.M
def denseAt (X : s.g.Node) (j : A) :=
  (c.Y (s.nodeRate u T X) j).filter (fun i => s.dense (u.x i))

def listDet : DenseList s u A where
  prob _ := c.w
  set X := s.denseAt u c ∅ X.val
  nn _ := c.nonneg
  total _ := c.total
  dense _ _ _ h := (mem_filter.mp h).2

def nodeVal (X : s.g.Node) : ℝ :=
  curve (s.colorList n) s.η s.q s.M
    (law f (fun j => (c.w j:ℝ)) (s.denseAt u c T X) a.W a.c) (coordQ X none)

lemma rNode_bounds (X : s.g.Node) :
    (0 ≤ s.rNode X ∧ s.rNode X ≤ 1) ∧ s.rNode X ≤ (s.g.L:ℚ)/s.M := by
  have h : 0 ≤ s.η+s.q*coordQ X none ∧ s.η+s.q*coordQ X none ≤ s.g.L := by
    exact_mod_cast s.time_bounds (t := (coordQ X none:ℝ)) (by exact_mod_cast coord_nn X none)
      (by exact_mod_cast coord_sparse X)
  exact ⟨⟨div_nonneg h.1 s.Mq.le,(div_le_one s.Mq).mpr
    (h.2.trans (by exact_mod_cast s.L_lt_M.le))⟩,div_le_div_of_nonneg_right h.2 s.Mq.le⟩

lemma rNode_cast (X : s.g.Node) :
    (s.rNode X:ℝ) = ((s.η:ℝ)+s.q*(coordQ X none:ℝ))/s.M := by simp [rNode]

lemma nodeVal_eq (X : s.g.Node) :
    s.nodeVal u c a T f X = s.armEval u a (s.rNode X) f (fun j => (c.w j:ℝ))
      c.Y (s.nodeRate u T X) := by
  simp only [nodeVal,armEval,armTest,curve,law_draw,s.rNode_cast,denseAt]

lemma denseAt_mono {X Z : s.g.Node} (h : X ≤ Z) (j : A) :
    s.denseAt u c T X j ⊆ s.denseAt u c T Z j := by
  intro i hi
  obtain ⟨hi,hd⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨c.nested _ _ (s.nodeRate_allowed u T X) (s.nodeRate_allowed u T Z)
    j i (s.nodeRate_mono u T h i) hi,hd⟩

lemma denseAt_diag (X : s.g.Diag) : s.denseAt u c T X.val = (s.listDet u c).set X := by
  funext j
  simp only [listDet,denseAt,s.nodeRate_diag u T X]

lemma denseAt_side {X : s.g.Node} (h : s.g.edge X none) :
    s.denseAt u c T (s.g.step X none) = s.denseAt u c T X := by
  funext j
  simp only [denseAt,s.nodeRate_sparse u T h]

lemma denseAt_mean (X : s.g.Node) (i : Fin n) (hd : s.dense (u.x i)) :
    marginal (fun j => (c.w j:ℝ)) (s.denseAt u c T X) i = s.nodeRate u T X i := by
  simpa only [marginal,denseAt,mem_filter,hd,and_true] using
    c.mean _ (s.nodeRate_allowed u T X) i

lemma denseAt_corner (i : Fin n) (hd : s.dense (u.x i)) :
    marginal (fun j => (c.w j:ℝ)) (s.denseAt u c T s.g.corner) i =
      if i ∈ T then (s.a:ℝ)+s.q else (s.a:ℝ) := by
  rw [s.denseAt_mean u c T _ _ hd,nodeRate,if_pos hd]
  by_cases hi : i ∈ T
  · rw [decide_eq_true hi,if_pos hi]
    have he (j : Fin s.g.d) : coordQ s.g.corner (some (j,true)) = 1 :=
      div_self s.g.m_q.ne'
    rw [he,denseRate,mul_one,Rat.cast_add]
  rw [decide_eq_false hi,if_neg hi]
  have he (j : Fin s.g.d) : coordQ s.g.corner (some (j,false)) = 0 := by
    change ((0:ℕ):ℚ)/s.g.m = 0
    simp
  rw [he,denseRate,mul_zero,add_zero]

lemma nodeVal_sum {X : s.g.Node} {Y : s.g.Diag} (h : X none = Y.val none) :
    s.nodeVal u c a T f X =
      ∑ j, (c.w j:ℝ)*∑ L, (s.openMass Y L:ℝ)*
        f (sample (s.denseAt u c T X j) a.W a.c L) := by
  have hr : s.rNode X = s.colorProb Y := by simp [rNode,colorProb,colorTime,coordQ,h]
  rw [s.nodeVal_eq,hr]
  unfold armEval
  apply sum_congr rfl
  intro j _
  rw [armTest,← product_law (s.fullColors n).1]
  simp only [mass_eq,payoff,denseAt,id_eq]

lemma nodeVal_bill (X : s.g.Node) :
    s.nodeVal u c a T (s.bill u T f true) X - s.nodeVal u c a T f X =
    excess (s.colorList n) s.η s.q s.M
      (law f (fun j => (c.w j:ℝ)) (s.denseAt u c T X) a.W a.c)
      (added f (fun j => (c.w j:ℝ)) (s.denseAt u c T X) a.W a.c (T ∩ s.sparseSet u))
      (coordQ X none) := by
  simp only [nodeVal,excess_eq,curve,s.bill_law]

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.denseAt_corner
#print axioms Tight.FiniteLP.Stage.nodeVal_sum
