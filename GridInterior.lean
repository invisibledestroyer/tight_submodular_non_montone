import GridShift

/-! 插值差表在稀疏坐标离开 0 后的统一界，以及两个表的内盒估计。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
variable {g : Mesh} {t : g.Space} {y : g.Var → ℝ} {ξ A : ℝ} {a z : g.Node}

lemma sparse_level (g : Mesh) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ v : g.Diag, g.candidate v ∧ ξ - g.h ≤ loc v.val none ∧ loc v.val none ≤ ξ ∧
      ∀ j b, loc v.val (some (j,b)) = 0 := by
  let n := ⌊(g.m:ℝ) * ξ⌋₊
  have hn : (n : ℝ) ≤ g.m * ξ := Nat.floor_le (mul_nonneg g.mpos.le hξ.le)
  have hn' : (g.m : ℝ) * ξ < n + 1 := Nat.lt_floor_add_one _
  have hnm : n ≤ g.m := by
    exact_mod_cast hn.trans (mul_le_of_le_one_right g.mpos.le hξ')
  let v : g.Node := fun i => match i with
    | none => ⟨n,Nat.lt_succ_of_le (hnm.trans g.long)⟩
    | some _ => 0
  refine ⟨⟨v,fun _ => rfl⟩,⟨hnm,?_⟩,?_,?_,?_⟩
  · intro j
    change ((0:ℕ):ℚ) ≤ _
    rw [Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (g.hp _).1.le
  · change ξ - 1/(g.m:ℝ) ≤ (n:ℝ)/g.m
    rw [le_div_iff₀ g.mpos,sub_mul,div_mul_cancel₀ _ g.mpos.ne']
    linarith only [hn']
  · exact (div_le_iff₀' g.mpos).mpr hn
  intro j b
  simp [loc,v]

lemma Cell.close (ha : Cell a t) (hz : Vertex a z) (i : g.Axis) :
    |loc z i - t i| ≤ g.h := by
  apply le_of_mul_le_mul_left _ g.mpos
  rw [← abs_of_pos g.mpos,← abs_mul,abs_of_pos g.mpos,mul_sub,loc_scale,
    h,mul_div_cancel₀ _ g.mpos.ne']
  obtain ⟨he,h₁,h₂⟩ := ha i
  unfold frac at h₁ h₂
  rcases hz i with e | e
  · rw [e]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [e,step_at he,Nat.cast_add,Nat.cast_one]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma table_sub (y : g.Var → ℝ) (t : g.Space) :
    table y true t - table y false t = interp (fun v => ev (g.D v) y) t := by
  simp only [table,D,ev_sub,interp_sub]

namespace Feas
variable (hy : g.Feas y) (h1 : y g.obj ≤ 1)
include hy h1

lemma D_uniform (ht : Inside t) (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (hm : g.h ≤ ξ/2) (hb : ξ ≤ t none) :
    interp (fun v => ev (g.D v) y) t ≤ 2/ξ := by
  obtain ⟨v,hc,hl,hu,he⟩ := g.sparse_level hξ hξ'
  have hv : loc v.val ≤ t := by
    rintro (_ | ⟨j,b⟩)
    · exact hu.trans hb
    rw [he]
    exact (ht _).1
  have hp : 0 < loc v.val none := by linarith
  have hn := (div_pos_iff_of_pos_right g.mpos).mp hp
  have hq : 0 < (v.val none).val := Nat.cast_pos.mp hn
  refine (hy.interp_diff_bound hq ht hv).trans ?_
  rw [div_le_div_iff₀ hn hξ]
  have ht' := (hy.score hc).trans h1
  have hL := (le_div_iff₀ g.mpos).mp (show ξ/2 ≤ loc v.val none by linarith)
  linarith only [hL, mul_le_mul_of_nonneg_right ht' (mul_nonneg g.mpos.le hξ.le)]

lemma U_uniform (k : Bool) (ht : Inside t) (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (hm : g.h ≤ ξ/2) (hb : ξ ≤ t none) (hA : 1 ≤ A) (hb' : t none ≤ A) :
    table y k t ≤ (1+A)/(g.minRate : ℝ)^2 + 2/ξ := by
  have hg := (hy.growth ht hA hb').trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by linarith) h1) (sq_nonneg _))
  cases k with
  | false => exact le_add_of_le_of_nonneg hg (by positivity)
  | true =>
    have hd := hy.D_uniform h1 ht hξ hξ' hm hb
    rw [← table_sub] at hd
    linarith only [hd,hg]

end Feas
end Tight.FiniteLP.Mesh

#print axioms Tight.FiniteLP.Mesh.Cell.close
#print axioms Tight.FiniteLP.Mesh.Feas.U_uniform
