import GridPadHessian

noncomputable section
namespace Tight.FiniteLP.Mesh.Recipe
open Tight.Lift Tight.Balance Real
variable {g : Mesh} (S : Recipe g) {q : ℚ} {x : X g.d}

lemma mix_nonpos (hx : box (g.addPair q) x) (i : g.Axis) :
    part S.d₀ i (g.rest x) + S.decay (x 0).1 * part S.gapL i (g.rest x) ≤ 0 := by
  obtain ⟨hd,hl⟩ := (S.table.d₀_ell S.hB S.hk _ (g.rest_box hx)).2.2 i
  have hv : S.decay (x 0).1 ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (hx 0).1 S.hr.le))
  rw [gapL,part_sub S.smooth_ell S.smooth_d₀]
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv)
    (show part S.d₀ i (g.rest x) ≤ 0 from hd)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ S.decay (x 0).1 from (exp_pos _).le)
    (show part S.ell i (g.rest x) ≤ 0 from hl)
  linarith only [h₁,h₂]

lemma a_nonpos (hx : box (g.addPair q) x) (i j : Lift.Axis g.d)
    (h : i = (0,true) ∨ j = (0,true)) : entry S.V x i j ≤ 0 := by
  rcases g.cases_axis i with rfl | ⟨i,rfl⟩ <;> rcases g.cases_axis j with rfl | ⟨j,rfl⟩
  · rw [S.entry_aa]
    have hh := (S.table.d₀_ell S.hB S.hk _ (g.rest_box hx)).2.1
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (neg_nonpos.mpr (div_nonneg zero_le_one S.hr.le))) (sub_nonneg.mpr hh)
  · rw [S.entry_a_old]
    exact S.mix_nonpos hx _
  · rw [S.entry_old_a]
    exact S.mix_nonpos hx _
  exfalso
  have hn (k : g.Axis) : g.oldAxis k ≠ (0,true) := by
    rcases k with _|⟨k,b⟩ <;> simp [oldAxis]
  exact h.elim (hn i) (hn j)

def localError (q : ℚ) (x : X g.d) : ℝ :=
  if πq (g.addPair q) x 0 ≤ 4*S.B then S.C*S.ρ else 0

lemma localError_nn (q : ℚ) (x : X g.d) : 0 ≤ S.localError q x := by
  unfold localError
  split
  · exact mul_nonneg S.costs.nn.2 S.hr.le
  exact le_rfl

lemma old_bound (hx : box (g.addPair q) x) (i j : g.Axis) :
    entry S.V x (g.oldAxis i) (g.oldAxis j) +
      entry (firstPad (g.addPair q) S.K S.B) x (g.oldAxis i) (g.oldAxis j) ≤ S.localError q x := by
  rw [S.entry_old,g.charge_match]
  have hc := S.table.entry_cost S.hp S.hb S.budget (hx 0).1 (hx 0).2.1 (g.rest_box hx) i j
  suffices S.arm (x 0).1 * p2 S.gapL i j (g.rest x) ≤ S.localError q x by
    linarith only [this,hc]
  unfold localError
  split
  · have hc' : |p2 S.gapL i j (g.rest x)| ≤ S.C := S.costs.second _ (g.rest_box hx) i j
    obtain ⟨hn,hr⟩ := S.arm_bounds (hx 0).1
    rw [mul_comm]
    exact mul_le_mul ((le_abs_self _).trans hc') hr hn S.costs.nn.2
  · rename_i hh
    have hr : 4*S.B < (x 0).1 + (x 0).2 := by
      simpa [πq,project,Lift.sparse] using lt_of_not_ge hh
    have hb : 2*S.B < g.rest x none := by
      change 2*S.B < (x 0).2
      linarith only [hr,S.hb,(hx 0).2.1]
    have hz : p2 S.gapL i j (g.rest x) = 0 := S.costs.zero _ hb i j
    rw [hz,mul_zero]

lemma first (hp : valid (g.addPair q)) (hx : box (g.addPair q) x) (i j : Lift.Axis g.d) :
    ∃ u, Curvature.FirstPad u ∧
      entry (S.V + firstPad (g.addPair q) S.K S.B) x i j ≤ u + S.localError q x := by
  refine ⟨0,.signed le_rfl,?_⟩
  rw [entry_add S.smooth_V (smooth_first _ _ _),zero_add]
  by_cases h : i = (0,true) ∨ j = (0,true)
  · exact (add_nonpos (S.a_nonpos hx i j h)
      (first_nonpos _ hp S.budget.nn S.hB x i j)).trans (S.localError_nn _ _)
  obtain ⟨a,rfl⟩ := (g.cases_axis i).resolve_left (not_or.mp h).1
  obtain ⟨b,rfl⟩ := (g.cases_axis j).resolve_left (not_or.mp h).2
  exact S.old_bound hx a b

end Tight.FiniteLP.Mesh.Recipe
#print axioms Tight.FiniteLP.Mesh.Recipe.first
