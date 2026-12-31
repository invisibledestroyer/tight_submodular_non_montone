import GridErrors

/-! 第 8.3 节中平移后的对角格点斜率一致有界。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
variable {g : Mesh} {y : g.Var → ℝ} {η σ A ξ r : ℝ}

lemma Feas.diag_abs (hy : g.Feas y) (h1 : y g.obj ≤ 1) {v : g.Diag} {i : g.Axis}
    (ha : 1 ≤ A) (hb : loc v.val none ≤ A) (hp : 0 < ξ)
    (hl : ξ ≤ loc v.val i) (hu : loc v.val i + ξ ≤ g.wall i) :
    |ev (g.s v i) y| ≤ ((1+A)/(g.minRate:ℝ)^2)/ξ := by
  let C := (1+A)/(g.minRate:ℝ)^2
  have hg : ev (g.U false v.val) y ≤ C := by
    have h := hy.growth (loc_inside v.val) ha hb
    rw [table,interp_node] at h
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by linarith) h1) (sq_nonneg _))
  have hh := mul_le_mul_of_nonneg_left hl g.mpos.le
  rw [loc_scale] at hh
  have hv : 0 < (v.val i).val := Nat.cast_pos.mp ((mul_pos g.mpos hp).trans_le hh)
  have hw := mul_le_mul_of_nonneg_left hu g.mpos.le
  rw [mul_add,loc_scale,wall,mul_div_cancel₀ _ g.mpos.ne'] at hw
  have he : g.edge v.val i :=
    Nat.cast_lt.mp (lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos g.mpos hp)) hw)
  have hc : 0 ≤ C := (hy.nonneg _ _).trans hg
  apply abs_le.mpr
  constructor
  · by_cases hn : 0 ≤ ev (g.s v i) y
    · exact (neg_nonpos.mpr (div_nonneg hc hp.le)).trans hn
    change -(C/ξ) ≤ _
    rw [← neg_div,div_le_iff₀ hp]
    apply le_of_mul_le_mul_left _ g.mpos
    linarith only [hy.diag_lower he,mul_le_mul_of_nonpos_right hw (le_of_not_ge hn),
      mul_le_mul_of_nonneg_left hg g.mpos.le]
  · by_cases hn : ev (g.s v i) y ≤ 0
    · exact hn.trans (div_nonneg hc hp.le)
    change _ ≤ C/ξ
    apply (le_div_iff₀ hp).mpr
    apply le_of_mul_le_mul_left _ g.mpos
    linarith only [hy.diag_upper hv,mul_le_mul_of_nonneg_right hh (le_of_not_ge hn),
      mul_le_mul_of_nonneg_left hg g.mpos.le]

lemma Around.level {x : g.Space} (hx : Paired x) (ha : Around x (η/2))
    (hη : 0 < η) (hm : g.h ≤ η/32) (hr : |r| ≤ η/4 + 2*g.h) (i : g.Axis) :
    η/8 ≤ loc (indexAt x hx r).val i ∧ loc (indexAt x hx r).val i + η/8 ≤ g.wall i := by
  have hv := (ha.inside (hr.trans (by linarith))).cell.distance i
  obtain ⟨hl,hu⟩ := ha i
  have h1 := hv.1
  have h2 := hv.2
  change η/8 ≤ loc (baseNode (translate x r)) i ∧
    loc (baseNode (translate x r)) i + η/8 ≤ g.wall i
  unfold translate at h1 h2 ⊢
  constructor <;> linarith only [h1,h2,hl,hu,(abs_le.mp hr).1,(abs_le.mp hr).2,hη,hm]

namespace Noise.Support
variable {w : g.Noise} {x : g.Space} (hw : w.Support η σ)
include hw

lemma margin_center (hx : Inside x) (hb : (1+η)*x none + 2*η + 1 ≤ g.L) :
    Around (w.arg η 0 x) (η/2) := by
  rintro (_ | ⟨j,b⟩)
  · rw [sparse_wall]
    change η/2 ≤ w.arg η σ x none ∧ w.arg η σ x none + η/2 ≤ g.L
    obtain ⟨hl,hu⟩ := hw.sparse hx
    constructor <;> linarith only [hl,hu,hb,hw.hη,hw.small]
  rw [dense_wall]
  exact ⟨(hw.center hx j b).1,by linarith only [(hw.center hx j b).2]⟩

lemma shifted_abs (hy : g.Feas y) (h1 : y g.obj ≤ 1) (hx : Inside x) (hd : Paired x)
    (hm : g.h ≤ η/32) (ha : 1 ≤ A) (hb : (1+η)*x none + 2*η + 1 ≤ A) (hL : A ≤ g.L)
    (hr : |r| ≤ width g σ) (i : g.Axis) :
    |ev (g.s (indexAt (w.arg η 0 x) (w.paired η hd) r) i) y| ≤
      ((1+A)/(g.minRate:ℝ)^2)/(η/8) := by
  have hc := hw.margin_center hx (hb.trans hL)
  have hr' : |r| ≤ η/4 + 2*g.h := hr.trans (add_le_add hw.narrow le_rfl)
  have he := hc.level (w.paired η hd) hw.hη hm hr' i
  refine hy.diag_abs h1 ha ?_ (by linarith only [hw.hη]) he.1 he.2
  have hh : |r| ≤ η/2 := by linarith only [hr',hm,hw.hη]
  apply ((hc.inside hh).cell.distance none).2.trans
  change w.arg η σ x none + r ≤ A
  linarith only [(hw.sparse hx).2,hb,hw.small,(abs_le.mp hh).2]

end Noise.Support
end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Noise.Support.shifted_abs
