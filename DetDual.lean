import DetRows
import ProductAverage

/-! Combining the rows of a fixed table with the actual residual solution
and endpoint price. All uses of the comparison set are internal to the proof. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Tight.Greedy Tight.Compare Tight.LocalMoves
variable {n : ℕ} {A : Type} [Fintype A] (s : Stage) (u : Point (Fin n))
    (d : DenseList s u A) (f : Greedy.Sub n → ℝ) (a : State (Fin n) (s.Color n))
    (g : s.g.Dense → Fin n → ℝ) (y : Greedy.Sub n → s.g.Var → ℝ)
    (O : Greedy.Sub n) {V R : ℝ}

theorem pass_of_fixed {M : Mat n} {test : Greedy.Sub n → Bool}
    (ht : ∀ Y, test Y = true ↔ M.ind Y)
    (hf : Submodular f) (hn : ∀ U, 0 ≤ f U) (ho : ∀ U, M.ind U → f U ≤ V)
    (hO : M.ind O) (hs : s.SparseGood u d M f V a) (h : s.FixedRows u d f a g y V R) :
    (s.g.alpha:ℝ)*(1-4*s.η)*f (s.retained u O) ≤ R +
      (∑ i, s.dirDet u d f a g i * (vertex O i - u.real i)) + s.η*V := by
  have hv := (hn _).trans (ho _ M.empty)
  have hc : budget s.g.weights * (s.g.kpass s.η:ℝ) ≤ (s.η:ℝ)/10 := by
    rw [s.g.weights_budget]
    exact_mod_cast s.budget_step.le
  obtain ⟨hp,hπ⟩ := s.piDet_bounds u d f a (Packing.ofMat M) ht hs.1 hf hn ho O
  rw [← s.rowsDet_direction u d f a g y O]
  refine deterministic_pass (s.rowsDet u d f a g y O) s.g.weights
    (s.g.rows_identity _ _ _ _ _ _) (by exact_mod_cast s.g.alpha_bounds.1)
    (by exact_mod_cast s.pos.le) (by exact_mod_cast (s.g.kpass_pos s.pos).le) hv hc
    (s.avg_witness u O f hf hn (fun T => y T s.g.wit) h.witness)
    (s.avg_const u O (fun T => y T s.g.obj) (fun _ => h.reward _)).le
    (s.avg_ordinary u O y (fun T hT => h.normal T
      (ho _ (M.down (Subset.trans inter_subset_left hT) hO))))
    (s.rowsDet_arms u d f a g y O h) ?_ ?_ ?_ hπ
  · intro X
    rw [s.rowsDet_gap u d f a g y O h X]
    apply (s.diff_singletons u d f a hf O X).trans_eq
    simp only [rowsDet,Mesh.rows,mSparse,vertex,mul_ite,mul_one,mul_zero,
      ← sum_filter,filter_mem_eq_inter,univ_inter,q,Rat.cast_sub,Rat.cast_one]
  · simp_rw [s.rowsDet_sparsePrice,s.rowsDet_sb u d f a g y O h]
    exact hs.2
  · apply hp.trans_eq
    change _ = (s.rowsDet u d f a g y O).diff s.g.topDiag
    rw [s.rowsDet_gap u d f a g y O h,s.kDet_eq,inter_comm]
    rfl

end Tight.FiniteLP.Stage

namespace Tight.FiniteLP.LowerValid
open Tight.Compare Tight.Sampling Finset
variable {η : ℚ} {gs : List Mesh} (h : LowerValid η gs)
    {n : ℕ} (u : Point (Fin n)) (f : Finset (Fin n) → ℝ)

def meanPrice (d : Fin gs.length → Fin n → ℝ) (i : Fin n) :=
  (∑ j, d j i) / gs.length

include h in
theorem det_average (O : Finset (Fin n)) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (r : Fin gs.length → ℝ) (d : Fin gs.length → Fin n → ℝ) {value : ℝ}
    (hb : ∀ j, r j ≤ value)
    (hp : ∀ j, ((h.pass j).g.alpha:ℝ)*(1-4*(η:ℝ))*f ((h.pass j).retained u O) ≤
      r j + (∑ i, d j i * (vertex O i - u.real i)) + η*f O) :
    ((floor gs:ℝ)-6*η)*f O ≤ value + ∑ i, meanPrice d i * (vertex O i - u.real i) := by
  apply Deterministic.bound (ι := Fin gs.length)
  refine ⟨fun j => ((h.pass j).g.alpha:ℝ),fun j => f ((h.pass j).retained u O),r,
    fun j => ∑ i, d j i * (vertex O i - u.real i),
    by exact_mod_cast h.1.le,?_,by exact_mod_cast (floor_mem gs).1,
    by exact_mod_cast (floor_mem gs).2,hn _,fun j => (good_at h.2.2.2 j).2,fun _ => hn _,
    by rw [Fintype.card_fin]; exact h.num_pos,h.many,?_,?_,?_,hp⟩
  · exact_mod_cast (show 4*η ≤ 1 by linarith only [h.2.1])
  · simp only [h.kept u]
    exact omission_loss h.2.2.2 u.x O hf hn
  · simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ => hb i))
  unfold meanPrice
  rw [sum_comm,mul_sum,Fintype.card_fin]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul,← mul_assoc,mul_div_cancel₀ _ h.num_pos.ne']

end Tight.FiniteLP.LowerValid
#print axioms Tight.FiniteLP.Stage.pass_of_fixed
#print axioms Tight.FiniteLP.LowerValid.det_average
