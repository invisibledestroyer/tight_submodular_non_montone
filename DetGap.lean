import DetValues

/-! The difference H−G decreases on dense moves and increases by at most
κ·V on each sparse move. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Mesh Tight.Compare Tight.Sampling Tight.LocalBound Tight.LocalMoves Tight.Greedy
variable {n : ℕ} {A : Type} [Fintype A] (s : Stage) (u : Point (Fin n))
    (c : Coupled s u A) (a : State (Fin n) (s.Color n))
    (T : Finset (Fin n)) {f : Finset (Fin n) → ℝ} {X : s.g.Node}
    {M : Mat n} {test : Finset (Fin n) → Bool} {V : ℝ}

lemma gap_edge (ht : ∀ U, test U = true ↔ M.ind U) (hw : s.res u M.ind a.W)
    (hf : Submodular f) (hn : ∀ U, 0 ≤ f U) (ho : ∀ U, M.ind U → f U ≤ V)
    {i : s.g.Axis} (he : s.g.edge X i) :
    let Δ := fun Z => s.nodeVal u c a T (s.bill u T f true) Z - s.nodeVal u c a T f Z
    (-((s.g.kpass s.η:ℝ)*V)) ≤ Δ X - Δ (s.g.step X i) := by
  dsimp only
  rw [s.nodeVal_bill,s.nodeVal_bill]
  have hm (j : A) : (0:ℝ) ≤ c.w j := by exact_mod_cast c.nonneg j
  have hv := (hn _).trans (ho _ M.empty)
  have hk := mul_nonneg (show (0:ℝ) ≤ s.g.kpass s.η by
    exact_mod_cast (s.g.kpass_pos s.pos).le) hv
  rcases i with _|⟨k,b⟩
  · have hy : (coordQ (s.g.step X none) none:ℝ) ≤ s.g.L := by
      exact_mod_cast coord_sparse (s.g.step X none)
    have hx : (0:ℝ) ≤ coordQ X none := by exact_mod_cast coord_nn X none
    have he' : (coordQ X none:ℝ) ≤ coordQ (s.g.step X none) none := by
      rw [s.step_b he]; exact le_add_of_nonneg_right s.g.h_pos.le
    have hh := s.excess_mesh u a (Packing.ofMat M) ht hw hf hn ho hm
      (by exact_mod_cast c.total) (D := s.denseAt u c T X)
      (fun _ _ h => (mem_filter.mp h).2) (T ∩ s.sparseSet u) hx he' hy
    have hh' : (coordQ (s.g.step X none) none:ℝ) - coordQ X none ≤ 1 := by
      rw [s.step_b he,add_sub_cancel_left,Mesh.h]
      exact (div_le_one s.g.mpos).mpr (by exact_mod_cast (show 1 ≤ s.g.m by have := s.g.hm; omega))
    rw [s.denseAt_side u c T he]
    have h := hh.trans (mul_le_of_le_one_left hk hh')
    linarith only [h]
  · have hd (j : A) : Disjoint
        (s.denseAt u c T (s.g.step X (some (k,b))) j \ s.denseAt u c T X j)
        (T ∩ s.sparseSet u) := by
      apply disjoint_left.mpr
      intro i hi ht'
      exact s.exclusive (mem_filter.mp (mem_inter.mp ht').2).2
        (mem_filter.mp (mem_sdiff.mp hi).1).2
    have hco : coordQ (s.g.step X (some (k,b))) none = coordQ X none := by
      simp [coordQ,step_off]
    rw [hco]
    apply (neg_nonpos.mpr hk).trans
    exact sub_nonneg.mpr (difference_dense hf hm a.W a.c (T ∩ s.sparseSet u)
      (s.denseAt_mono u c T (lt_step he).le) hd
      (by exact_mod_cast s.q_range.1.le) (s.node_prob X))

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.gap_edge
