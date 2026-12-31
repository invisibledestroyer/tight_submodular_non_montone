import DetThinning
import DenseArmIdentity

/-! Rows evaluated on a fixed comparison set, before averaging.
The output direction below has no comparison set as an argument. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Tight.Greedy Tight.Compare Tight.LocalMoves
variable {n : ℕ} {A : Type} [Fintype A] (s : Stage) (u : Point (Fin n))
    (d : DenseList s u A) (f : Greedy.Sub n → ℝ) (a : State (Fin n) (s.Color n))
    (g : s.g.Dense → Fin n → ℝ) (y : Greedy.Sub n → s.g.Var → ℝ)

structure FixedRows (V R : ℝ) : Prop where
  support : ∀ j i, i ∉ s.armSet u j.2 → g j i = 0
  plus : ∀ T (j : s.g.Dense), ev (s.g.s j.1 (some (j.2,true))) (y T) =
    ∑ i ∈ s.armSet u j.2 ∩ T, g j i
  minus : ∀ T (j : s.g.Dense), ev (s.g.s j.1 (some (j.2,false))) (y T) =
    ∑ i ∈ s.armSet u j.2 \ T, g j i
  sparse : ∀ T X, ev (s.g.s X none) (y T) = s.sbDet u d f a X
  gap : ∀ T (X : s.g.Diag), ev (s.g.D X.val) (y T) = s.diffDet u d f a T X
  witness : ∀ T, (1-3*(s.η:ℝ))*f (s.retained u T) ≤ y T s.g.wit
  reward : ∀ T, y T s.g.obj = R
  normal : ∀ T, f (T ∩ s.sparseSet u) ≤ V → ∀ r,
    -((s.g.kpass s.η:ℝ)*V) ≤ ev (s.g.normal r) (y T)

def mSparse (X : s.g.Diag) (i : Fin n) :=
  if i ∈ s.sparseSet u then s.mDet u d f a X i else 0

def rowsDet (O : Greedy.Sub n) := s.g.rows (s.avgRows u O y) u.real (vertex O) g
  (s.mSparse u d f a) (s.piDet u d f a)

def dirDet (i : Fin n) :=
  (∑ j : s.g.Dense, ((s.g.p j.2:ℝ)/u.real i) * (s.g.weights.neg j - s.g.weights.pos j) * g j i)
    + s.dsDet u d f a i - s.g.weights.last * s.piDet u d f a i

variable (O : Greedy.Sub n) {V R : ℝ}

lemma rowsDet_sparsePrice (i : Fin n) :
    sparsePrice (s.rowsDet u d f a g y O) s.g.weights (1-(s.η:ℝ)) i = s.dsDet u d f a i := by
  by_cases h : i ∈ s.sparseSet u <;> simp [sparsePrice,rowsDet,Mesh.rows,mSparse,dsDet,h,q]

lemma rowsDet_direction :
    pairing (s.rowsDet u d f a g y O) s.g.weights (1-(s.η:ℝ)) =
      ∑ i, s.dirDet u d f a g i * (vertex O i - u.real i) := by
  unfold pairing direction
  simp_rw [s.rowsDet_sparsePrice]
  rfl

lemma rowsDet_arms (h : s.FixedRows u d f a g y V R) :
    ArmSlopes (s.rowsDet u d f a g y O) := by
  constructor
  · intro j i
    by_cases hi : i ∈ s.armSet u j.2
    · exact Or.inr (s.arm_pos u j.2 hi).ne'
    exact Or.inl (h.support j i hi)
  · intro j
    change ev _ (s.avgRows u O y) = ∑ i, vertex O i * ((s.g.p j.2:ℝ)/u.real i) * g j i
    unfold avgRows
    rw [ev_avg (s.thinWt u O) (fun T => y (s.thin u O T))]
    simp_rw [h.plus _ j]
    apply s.arm_plus u O j.2 _ _ _ (h.support j)
    intro i hi
    obtain ⟨hd,hj⟩ := (s.arm_mem u j.2 i).mp hi
    rw [s.thin_dense u O i hd,hj]
  · intro j
    simp only [rowsDet,Mesh.rows]
    unfold avgRows
    rw [ev_avg (s.thinWt u O) (fun T => y (s.thin u O T)),
      ev_avg (s.thinWt u O) (fun T => y (s.thin u O T))]
    simp_rw [h.plus _ j,h.minus _ j]
    exact s.arm_minus u j.2 _ _ (s.thin u O) (h.support j) (s.thin_prob u O).2

lemma rowsDet_gap (h : s.FixedRows u d f a g y V R) (X : s.g.Diag) :
    (s.rowsDet u d f a g y O).diff X = s.diffDet u d f a O X := by
  change ev (s.g.D X.val) (s.avgRows u O y) = _
  unfold avgRows
  rw [ev_avg (s.thinWt u O) (fun T => y (s.thin u O T))]
  apply s.avg_const u O (fun T => ev (s.g.D X.val) (y T))
  intro T
  rw [h.gap _ X]
  simp only [diffDet,s.thin_sparse]

lemma rowsDet_sb (h : s.FixedRows u d f a g y V R) (X : s.g.Diag) :
    (s.rowsDet u d f a g y O).sb X = s.sbDet u d f a X := by
  change ev (s.g.s X none) (s.avgRows u O y) = _
  unfold avgRows
  rw [ev_avg (s.thinWt u O) (fun T => y (s.thin u O T))]
  exact s.avg_const u O (fun T => ev (s.g.s X none) (y T)) (fun _ => h.sparse _ X)

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.rowsDet_arms
#print axioms Tight.FiniteLP.Stage.rowsDet_gap
#print axioms Tight.FiniteLP.Stage.rowsDet_direction
