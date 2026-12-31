import GridNear

/-! 第 (8.3) 式的仿射代入。先逐点验证积分前的盒约束与 (8.5)。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
variable {g : Mesh}

structure Noise (g : Mesh) where
  θ : ℝ
  s : ℝ
  u : Fin g.d → ℝ
  v : Fin g.d → Bool → ℝ

namespace Noise
variable (w : Noise g)

def arg (η σ : ℝ) (x : g.Space) : g.Space
  | none => w.θ * x none + w.s
  | some (j,b) => (1-2*η) * x (some (j,b)) + w.u j + σ * w.v j b

structure Support (η σ : ℝ) : Prop where
  hη : 0 < η
  small : η < 1/8
  hσ : 0 ≤ σ
  narrow : σ ≤ η/4
  theta : 1 ≤ w.θ ∧ w.θ ≤ 1+η
  bias : η ≤ w.s ∧ w.s ≤ 2*η
  pair : ∀ j, η/2 ≤ w.u j ∧ w.u j ≤ 3*η/2
  side : ∀ j b, |w.v j b| ≤ 1

namespace Support
variable {w} {η σ : ℝ} (hw : w.Support η σ) {x : g.Space} {y : g.Var → ℝ}
include hw

lemma offset (j : Fin g.d) (b : Bool) :
    -σ ≤ σ * w.v j b ∧ σ * w.v j b ≤ σ := by
  apply abs_le.mp
  rw [abs_mul,abs_of_nonneg hw.hσ]
  exact mul_le_of_le_one_right hw.hσ (hw.side j b)

lemma sparse (hx : Inside x) :
    η ≤ w.arg η σ x none ∧ w.arg η σ x none ≤ (1+η) * x none + 2*η := by
  rw [arg]
  exact ⟨le_add_of_nonneg_of_le (mul_nonneg (zero_le_one.trans hw.theta.1) (hx none).1)
    hw.bias.1, add_le_add (mul_le_mul_of_nonneg_right hw.theta.2 (hx none).1) hw.bias.2⟩

lemma dense (hx : Inside x) (j : Fin g.d) (b : Bool) :
    η/4 ≤ w.arg η σ x (some (j,b)) ∧ w.arg η σ x (some (j,b)) ≤ 1-η/4 := by
  have h0 : 0 ≤ 1-2*η := by linarith only [hw.small]
  have h1 := mul_nonneg h0 (hx (some (j,b))).1
  have h2 := mul_le_of_le_one_right h0 (hx.dense j b)
  rw [arg]
  obtain ⟨hl,hu⟩ := hw.pair j
  obtain ⟨hl',hu'⟩ := hw.offset j b
  constructor <;> linarith only [h1,h2,hl,hu,hl',hu',hw.narrow]

lemma interior (hx : Inside x) (i : g.Axis) : η/4 ≤ w.arg η σ x i := by
  rcases i with _ | ⟨j,b⟩
  · linarith only [(hw.sparse hx).1,hw.hη]
  exact (hw.dense hx j b).1

lemma inside (hx : Inside x) (hb : w.arg η σ x none ≤ g.L) : Inside (w.arg η σ x) := by
  intro i
  refine ⟨(show 0 ≤ η/4 by linarith only [hw.hη]).trans (hw.interior hx i),?_⟩
  rcases i with _ | ⟨j,b⟩
  · rw [cap,Nat.cast_mul,mul_comm (g.L:ℝ)]
    exact mul_le_mul_of_nonneg_left hb g.mpos.le
  exact mul_le_of_le_one_right g.mpos.le
    ((hw.dense hx j b).2.trans (sub_le_self _ (by linarith only [hw.hη])))

lemma short (hx : Inside x) (hb : x none ≤ 1) : w.arg η σ x none ≤ 2 := by
  have hh := mul_le_of_le_one_right (by linarith only [hw.hη] : 0 ≤ 1+η) hb
  linarith only [hh,(hw.sparse hx).2,hw.small]

lemma inside_short (hx : Inside x) (hb : x none ≤ 1) : Inside (w.arg η σ x) :=
  hw.inside hx ((hw.short hx hb).trans (by exact_mod_cast g.hL))

lemma separation (hx : ∀ j, x (some (j,true)) = x (some (j,false))) (i : g.Axis) :
    w.arg η σ x i - lesser (w.arg η σ x) i ≤ 2*σ := by
  rcases i with _ | ⟨j,b⟩
  · rw [lesser,sub_self]
    linarith only [hw.hσ]
  simp only [lesser,arg]
  rw [sub_le_iff_le_add',← sub_le_iff_le_add,le_min_iff]
  have he : x (some (j,b)) = x (some (j,false)) := by cases b <;> simp [hx j]
  rw [he,hx j]
  constructor <;> linarith only [(hw.offset j b).2,(hw.offset j true).1,(hw.offset j false).1]

lemma scaled (hx : Inside x) (hb : x none ≤ 1)
    (hd : ∀ j, x (some (j,true)) ≤ g.p j) (i : g.Axis) :
    lesser (w.arg η σ x) i ≤ (1+3*η/(g.minRate:ℝ)) * g.rates i := by
  have hm := g.minRate_pos
  have he := hw.hη
  have h0 : 0 ≤ 3*η/(g.minRate:ℝ) := by positivity
  have e := div_mul_cancel₀ (3*η) hm.ne'
  rcases i with _ | ⟨j,b⟩
  · rw [lesser,rates,mul_one]
    have hh := mul_le_of_le_one_right (by linarith : 0 ≤ 1+η) hb
    linarith only [(hw.sparse hx).2,hh,e,
      mul_le_of_le_one_right h0 g.minRate_lt.le]
  rw [lesser,rates]
  apply le_trans (min_le_left _ _)
  rw [arg]
  have hx' := mul_le_of_le_one_left (hx (some (j,true))).1 (show 1-2*η ≤ 1 by linarith)
  linarith only [e,mul_le_mul_of_nonneg_left (g.minRate_le j).1 h0,
    hx',hd j,(hw.pair j).2,(hw.offset j true).2,hw.narrow,he]

lemma G (hy : g.Feas y) (h1 : y g.obj ≤ 1) (hm : 3*η ≤ (g.minRate:ℝ))
    (hx : Inside x) (hb : x none ≤ 1)
    (hd : ∀ j, x (some (j,true)) ≤ g.p j)
    (he : ∀ j, x (some (j,true)) = x (some (j,false))) :
    table y false (w.arg η σ x) ≤ (1 + 3/(g.minRate:ℝ) * η) * y g.obj +
      48/(η*(g.minRate:ℝ)^2) * (g.h + σ) := by
  let k := 1+3*η/(g.minRate:ℝ)
  have hp := g.minRate_pos
  have ht := hw.hη
  have hk : 1 ≤ k := le_add_of_nonneg_right (by positivity)
  have hk' : k ≤ 2 := by unfold k; linarith only [(div_le_one hp).mpr hm]
  have hh := hy.near_uniform h1 (hw.inside_short hx hb) hk (by linarith : 0 < η/4)
    (by linarith only [hw.hσ] : 0 ≤ 2*σ) (hw.interior hx) (hw.separation he)
    (hw.scaled hx hb hd) (by norm_num) (hw.short hx hb)
  rw [show (1 + 3/(g.minRate:ℝ) * η) = k by unfold k; ring]
  refine hh.trans (add_le_add le_rfl ?_)
  have hz := hw.hσ
  have hz' := g.h_pos
  calc
    _ ≤ (2*(1+2) / (η/4*(g.minRate:ℝ)^2)) * (2*(g.h+σ)) :=
      mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk' (by norm_num))
        (by positivity)) (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

lemma H (hy : g.Feas y) : (1-2*η)^2 ≤ table y true (w.arg η σ (loc g.corner)) := by
  have hc : loc g.corner none = 0 := by simp [loc,corner]
  have hx := loc_inside g.corner
  refine hy.witness (hw.inside_short hx (by rw [hc]; norm_num))
    (by linarith only [hw.hη]) (by linarith only [hw.small]) ?_ ?_ ?_
  · intro j
    have e : loc g.corner (some (j,true)) = 1 := div_self g.mpos.ne'
    rw [arg,e]
    linarith only [(hw.pair j).1,(hw.offset j true).1,hw.narrow,hw.hη]
  · intro j
    have e : loc g.corner (some (j,false)) = 0 := by simp [loc,corner]
    rw [arg,e]
    linarith only [(hw.pair j).2,(hw.offset j false).2,hw.narrow,hw.hη]
  rw [arg,hc,mul_zero,zero_add]
  exact hw.bias.2

end Support
end Noise
end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Noise.Support.G
#print axioms Tight.FiniteLP.Mesh.Noise.Support.H
