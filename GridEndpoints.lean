import GridInterior

/-! 从端点割线估计推得网格稀疏方向上的长区间斜率界。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open Function
variable {g : Mesh} {a z : g.Node} {i : g.Axis} {t : g.Space} {y : g.Var → ℝ}
  {ξ A d C : ℝ}

def wall (g : Mesh) (i : g.Axis) : ℝ := g.cap i / (g.m:ℝ)
@[simp] lemma sparse_wall (g : Mesh) : g.wall none = g.L := by
  rw [wall,cap,Nat.cast_mul,mul_div_cancel_right₀ _ g.mpos.ne']

@[simp] lemma dense_wall (j : Fin g.d) (b : Bool) : g.wall (some (j,b)) = 1 := by
  rw [wall,cap,div_self g.mpos.ne']

lemma slope_lower (hy : g.Feas y) (k : Bool) (he : g.edge z i)
    (hd : 0 < d) (hz : d ≤ g.wall i - loc z i) (hc : ev (g.U k z) y ≤ C) :
    -(C / d) ≤ ev (g.slope k z i) y := by
  by_cases h : 0 ≤ ev (g.slope k z i) y
  · exact (neg_nonpos.mpr (div_nonneg ((hy.nonneg _ _).trans hc) hd.le)).trans h
  have hf := hy.forward k he
  have hh := mul_le_mul_of_nonneg_left hz g.mpos.le
  rw [mul_sub,loc_scale,wall,mul_div_cancel₀ _ g.mpos.ne'] at hh
  rw [← neg_div,div_le_iff₀ hd]
  apply le_of_mul_le_mul_left _ g.mpos
  linarith only [hf,mul_le_mul_of_nonpos_right hh (le_of_not_ge h),
    mul_le_mul_of_nonneg_left hc g.mpos.le]

lemma prev_step (h : g.edge z i) : g.prev (g.step z i) i = z := by
  funext j
  by_cases hj : j = i
  · subst j
    apply Fin.ext
    rw [prev_at,step_at h,Nat.add_sub_cancel]
  rw [prev_off hj,step_off hj]

lemma slope_upper (hy : g.Feas y) (k : Bool) (he : g.edge z i)
    (hd : 0 < d) (hz : d ≤ loc z i) (hc : ev (g.U k z) y ≤ C) :
    ev (g.slope k z i) y ≤ C / d := by
  by_cases h : ev (g.slope k z i) y ≤ 0
  · exact h.trans (div_nonneg ((hy.nonneg _ _).trans hc) hd.le)
  have h' : 0 < (g.step z i i).val := by rw [step_at he]; omega
  have hf := hy.backward k h'
  rw [prev_step he,step_at he,Nat.cast_add,Nat.cast_one] at hf
  have hh := mul_le_mul_of_nonneg_left hz g.mpos.le
  rw [loc_scale] at hh
  apply (le_div_iff₀ hd).mpr
  apply le_of_mul_le_mul_left _ g.mpos
  linarith only [hf,ev_slope k z i y,mul_le_mul_of_nonneg_right hh (le_of_not_ge h),
    mul_le_mul_of_nonneg_left hc g.mpos.le]

lemma cell_lower (ha : Cell a t) (F : g.Node → ℝ)
    (he : ∀ v, Vertex a v → v i = a i → C ≤ g.m * (F (g.step v i) - F v)) :
    C ≤ partialCell a t F i := by
  let x := update g.origin.val i (a i)
  have hx : ∀ j, j ∉ g.axes.erase i → x j = a j ∨ x j = g.step a j j := by
    intro j hj
    have h := axis_rest hj
    subst j
    simp [x]
  exact (sweep_const a t (g.axes.erase i) x C).ge.trans (sweep_le ha hx fun v hv heq =>
    he v hv (by simpa [x] using heq i (axis_out i)))

lemma Cell.lower_face (ha : Cell a t) (he : z i = a i) : loc z i ≤ t i := by
  apply le_of_mul_le_mul_left _ g.mpos
  rw [loc_scale,he]
  exact sub_nonneg.mp (ha i).2.1

lemma Feas.cell_b (hy : g.Feas y) (h1 : y g.obj ≤ 1) (k : Bool) (ha : Cell a t)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hm : g.h ≤ ξ/2)
    (hb : ξ + g.h ≤ t none) (hb' : t none ≤ A) (hA : 1 ≤ A) (hL : A < g.L) :
    -(((1+A)/(g.minRate:ℝ)^2+2/ξ)/(g.L-A)) ≤
      partialCell a t (fun v => ev (g.U k v) y) none := by
  apply cell_lower ha
  intro v hv he
  rw [← ev_slope]
  have hv' := (ha.lower_face he).trans hb'
  have hl : ξ ≤ loc v none := by linarith only [hb,(abs_le.mp (ha.close hv none)).1]
  have hu := hy.U_uniform h1 k (loc_inside v) hξ hξ' hm hl hA hv'
  rw [table,interp_node] at hu
  apply slope_lower hy k _ (sub_pos.mpr hL) _ hu
  · unfold edge
    rw [he]
    exact (ha none).1
  rw [sparse_wall]
  exact sub_le_sub le_rfl hv'

lemma Noise.Support.sparse_deriv {η σ : ℝ} {w : g.Noise} (hw : w.Support η σ)
    (hy : g.Feas y) (h1 : y g.obj ≤ 1) (k : Bool) (hx : Inside t)
    (hm : g.h ≤ η/4) (hA : 1 ≤ A) (hb : (1+η) * t none + 2*η ≤ A) (hL : A < g.L) :
    -((1+η)*((1+A)/(g.minRate:ℝ)^2+4/η)/(g.L-A)) ≤
      w.θ * partialCell (baseNode (w.arg η σ t)) (w.arg η σ t)
        (fun v => ev (g.U k v) y) none := by
  have he := hw.hη
  have hl := hw.sparse hx
  have ha := hl.2.trans hb
  have hg := hy.cell_b h1 k (hw.inside hx (ha.trans hL.le)).cell (half_pos he)
    (by linarith only [hw.small]) (by linarith only [hm]) (by linarith only [hl.1,hm,he]) ha hA hL
  rw [show 2/(η/2) = 4/η by ring] at hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (zero_le_one.trans hw.theta.1))
  rw [mul_div_assoc,mul_neg,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right hw.theta.2 (div_nonneg
    (add_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (by positivity)) (sub_nonneg.mpr hL.le))

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.slope_upper
#print axioms Tight.FiniteLP.Mesh.Noise.Support.sparse_deriv
