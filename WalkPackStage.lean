import WalkPackPoint
import DetRoundJoint

/-! The grid denominator depends on the pass, not on its dense
coupling, ground size or input point. Only finitely many marginal
values occur, even when probabilities of the atoms have other
denominators. -/
namespace Tight.FiniteLP.Stage
open Finset Tight.GridRound Tight.DetRound Tight.LocalMoves
variable (s : Stage)

def gridDen : ℕ :=
  (∏ X : s.g.Diag, (s.colorProb X).den) *
    ∏ t : s.g.Diag × Fin s.g.d,
      (s.denseRate (Mesh.coordQ t.1.val (some (t.2,false)))).den

lemma gridDen_pos : 0 < s.gridDen :=
  Nat.mul_pos (prod_pos fun _ _ => Rat.den_pos _) (prod_pos fun _ _ => Rat.den_pos _)

lemma gridDen_color (X : s.g.Diag) : (s.colorProb X).den ∣ s.gridDen :=
  (dvd_prod_of_mem (fun Y => (s.colorProb Y).den) (mem_univ X)).trans (dvd_mul_right _ _)

lemma gridDen_dense (X : s.g.Diag) (j : Fin s.g.d) :
    (s.denseRate (Mesh.coordQ X.val (some (j,false)))).den ∣ s.gridDen :=
  (dvd_prod_of_mem (fun t : s.g.Diag × Fin s.g.d =>
    (s.denseRate (Mesh.coordQ t.1.val (some (t.2,false)))).den)
    (mem_univ (X,j))).trans (dvd_mul_left _ _)

variable {n : ℕ} {A : Type} [Fintype A] (u : Point (Fin n))
    (a : State (Fin n) (s.Color n)) (X : s.g.Diag) (c : Coupled s u A)
    {P : Finset (Fin n) → Prop} {test : Finset (Fin n) → Bool}

lemma joint_denom (hw : a.W ⊆ s.sparseSet u) (i : Fin n) :
    (margQ (s.jointMass u (s.listDet u c) X) (s.jointSet u (s.listDet u c) a X) i).den ∣
      s.gridDen := by
  by_cases hi : i ∈ a.W
  · rw [s.joint_sparse u _ a X hw hi]
    exact s.gridDen_color X
  rw [s.joint_dense u _ a X hi]
  by_cases hd : s.dense (u.x i)
  · have he : margQ ((s.listDet u c).prob X) ((s.listDet u c).set X) i =
        s.denseRate (Mesh.coordQ X.val (some (s.idx (u.x i),false))) := by
      apply Rat.cast_injective (α := ℝ)
      rw [marg_cast]
      change Compare.marginal (fun j => (c.w j:ℝ)) (s.denseAt u c ∅ X.val) i = _
      rw [s.denseAt_mean u c ∅ _ _ hd,nodeRate,if_pos hd]
      simp only [notMem_empty,decide_false]
    rw [he]
    exact s.gridDen_dense _ _
  have hn (j : A) : i ∉ (s.listDet u c).set X j :=
    fun h => hd ((s.listDet u c).dense _ _ _ h)
  simp [margQ,hn]

lemma packed_rank (M : Packing.Independent P) (ht : ∀ U, test U = true ↔ P U)
    {W : Finset (Fin n)} (hw : s.res u P W) (B : Finset (Fin n)) :
    (∑ i ∈ B, s.packedRate u W i) ≤ (Packing.rank test B:ℚ) := by
  have hcap := (Packing.capacity Prod.fst M ht (l := s.edges (Fin n))
    (fun e => Encodable.mem_sortedUniv e) (s.packedLabels u W)).mp hw.2 B
  rw [Fintype.card_fin] at hcap
  simp_rw [← s.packed_rate_eq u hw.1]
  rw [← sum_mul,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
  have h : (((s.packedLabels u W).filter fun z => z.1 ∈ B).card:ℚ) ≤
      (s.M:ℚ) * Packing.rank test B := by exact_mod_cast hcap
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1/(s.M:ℚ))).trans_eq
    (by have h' := s.Mq; field_simp)

theorem grid_start (M : Packing.Independent P) (ht : ∀ U, test U = true ↔ P U)
    (hw : s.res u P a.W) (hx : s.g.candidate X) :
    let p := margQ (s.jointMass u (s.listDet u c) X) (s.jointSet u (s.listDet u c) a X)
    let z := gridStart s.gridDen p
    Feasible (capacity s.gridDen test) z ∧ TightAt (capacity s.gridDen test) z univ ∧
      ∀ i, (z (some i):ℚ)/s.gridDen = p i := by
  intro p z
  have hp (i : Fin n) : 0 ≤ p i := by
    unfold p margQ
    apply sum_nonneg
    intro o _
    split
    · exact s.joint_nn u _ X o
    exact le_rfl
  have hd : ∀ i, (p i).den ∣ s.gridDen := s.joint_denom u a X c hw.1
  have hr (B : Finset (Fin n)) : (∑ i ∈ B, p i) ≤ (Packing.rank test B:ℚ) :=
    (sum_le_sum (fun i _ => s.joint_marginal u a X c hw.1 hx i)).trans
      (s.packed_rank u M ht hw B)
  obtain ⟨hf,htop⟩ := gridStart_ok hp hd hr
  exact ⟨hf,htop,gridStart_rate s.gridDen_pos hp hd⟩

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.gridDen_pos
#print axioms Tight.FiniteLP.Stage.joint_denom
#print axioms Tight.FiniteLP.Stage.packed_rank
#print axioms Tight.FiniteLP.Stage.grid_start
