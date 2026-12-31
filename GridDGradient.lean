import GridDrop

/-! 第 (8.6) 式。常数仅依赖稠密对数与固定的平滑宽度 η。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open Filter Topology Set
open scoped ContDiff
variable {g : Mesh} {x : g.Space} {η σ L δ C : ℝ} {y : g.Var → ℝ}

def diffTable (η σ : ℝ) (y : g.Var → ℝ) := smoothTable η σ y true - smoothTable η σ y false

namespace Feas
variable (hy : g.Feas y) (h : Widths η σ) (h1 : y g.obj ≤ 1) (hm : g.h ≤ η/2)
include hy h h1 hm

lemma D_part_of_drop (hx : 0 ≤ x none) (i : g.Axis) (hd : 0 < δ)
    (hh : ∀ t : ℝ, 0 ≤ t → t ≤ δ →
      mollify η σ (capped η y) x - mollify η σ (capped η y) (x+t • stepVec i) ≤ C*t) :
    |part (diffTable η σ y) i x| ≤ C := by
  unfold diffTable
  have hf : ContDiff ℝ ∞ (smoothTable η σ y true - smoothTable η σ y false) := (smoothTable_contDiff h.he h.hs y true).sub (smoothTable_contDiff h.he h.hs y false)
  rw [abs_of_nonpos (hy.smooth_D_part h x i),neg_le]
  apply ge_of_tendsto (part_limit hf x i)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)]
    with t ht hd'
  have ht' : 0 < t := ht
  have hx' := hx.trans (le_bump x ht'.le i none)
  rw [Pi.sub_apply,Pi.sub_apply,hy.capped_eq h h1 hm hx',hy.capped_eq h h1 hm hx,
    inv_mul_eq_div,le_div_iff₀ ht']
  linarith only [hh t ht'.le (le_of_lt hd')]

lemma D_dense (hl : Kernel.Cost (g.center η) (η/4) L) (hx : 0 ≤ x none)
    (j : Fin g.d) (b : Bool) :
    |part (diffTable η σ y) (some (j,b)) x| ≤ L * (2/η) := by
  apply hy.D_part_of_drop h h1 hm hx _ zero_lt_one
  intro t ht ht'
  exact h.dense_drop hl (capped_cont _ _) (hy.capped_mono _) (div_nonneg (by norm_num) h.he.le)
    (hy.capped_bound h.he) x j b ht ht'

lemma D_sparse (hl : Kernel.Cost (middle η) (η/2) L) (hx : 0 < x none) :
    |part (diffTable η σ y) none x| ≤ 2 * L * (2/η) / x none := by
  apply hy.D_part_of_drop h h1 hm hx.le _ (half_pos hx)
  intro t ht ht'
  exact h.sparse_drop hl (capped_cont _ _) (hy.capped_mono _) (div_nonneg (by norm_num) h.he.le)
    (hy.capped_bound h.he) hx ht (by linarith only [ht'])

end Feas

theorem D_bounds (d : ℕ) (he : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Mesh, g.d = d → ∀ σ : ℝ, Widths η σ → g.h ≤ η/2 →
      ∀ y : g.Var → ℝ, g.Feas y → y g.obj ≤ 1 →
      ∀ x : g.Space, Inside x → (1+η)*x none+2*η ≤ g.L →
        (0 ≤ diffTable η σ y x ∧ diffTable η σ y x ≤ C) ∧
        (∀ j b, |part (diffTable η σ y) (some (j,b)) x| ≤ C) ∧
        ∀ B : ℝ, 0 < B → B ≤ x none → |part (diffTable η σ y) none x| ≤ C / B := by
  let c : Option (Fin d) → ℝ := fun i => match i with
    | none => 3*η/2
    | some _ => η
  obtain ⟨L,hL⟩ := Kernel.exists_cost c (show 0 < η/4 by positivity)
  obtain ⟨K,hK⟩ := Kernel.exists_cost (middle η) (half_pos he)
  have h0 := hL.1
  have k0 := hK.1
  let C := 2/η + L*(2/η) + 2*K*(2/η)
  have hc : 0 < C := by unfold C; positivity
  have h₂ : 2/η ≤ C := by
    unfold C
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hd : L*(2/η) ≤ C := by
    unfold C
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hs : 2*K*(2/η) ≤ C := by unfold C; exact le_add_of_nonneg_left (by positivity)
  refine ⟨C,hc,?_⟩
  intro g eg σ h hm y hy h1 x hx hb
  subst d
  have hl : Kernel.Cost (g.center η) (η/4) L := by
    rw [show g.center η = c from by funext i; cases i <;> rfl]
    exact hL
  refine ⟨⟨hy.smooth_D_nonneg h x,(hy.smooth_D_bound h h1 hm hx hb).trans h₂⟩,
    fun j b => (hy.D_dense h h1 hm hl (hx none).1 j b).trans hd, ?_⟩
  intro B hp hB
  have hx' := hp.trans_le hB
  exact (hy.D_sparse h h1 hm hK hx').trans
    ((div_le_div_of_nonneg_right hs hx'.le).trans (div_le_div_of_nonneg_left hc.le hp hB))

end Tight.FiniteLP.Mesh

#print axioms Tight.FiniteLP.Mesh.D_bounds
