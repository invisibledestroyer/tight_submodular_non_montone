import GridNarrow

/-! 非均匀密度的两条臂只需一个阶梯函数的平移差。
    两端点各自满足精确的 LP 平衡。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open MeasureTheory
open scoped ContDiff
variable {g : Mesh} {x : g.Space} {η σ A : ℝ} {y : g.Var → ℝ}

def transverse (σ : ℝ) (y : g.Var → ℝ) (j : Fin g.d) (u : g.Shared) :=
  (1-(g.p j:ℝ))*part (tinyG σ y) (some (j,true)) (dup u) -
    g.p j * part (tinyG σ y) (some (j,false)) (dup u)

def residual (σ : ℝ) (y : g.Var → ℝ) (θ : Stretch) (u : g.Shared) :=
  tinyD σ y (dup u) - θ () * part (tinyG σ y) none (dup u)

lemma smooth_dup (g : Mesh) : ContDiff ℝ ∞ (dup (g := g)) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ (i.map Prod.fst)

lemma transverse_smooth (hs : 0 < σ) (y : g.Var → ℝ) (j : Fin g.d) :
    ContDiff ℝ ∞ (transverse σ y j) := by
  exact (contDiff_const.mul ((part_smooth (tinyG_smooth hs y) _).comp (smooth_dup g))).sub
    (contDiff_const.mul ((part_smooth (tinyG_smooth hs y) _).comp (smooth_dup g)))

lemma residual_smooth (hs : 0 < σ) (y : g.Var → ℝ) (θ : Stretch) :
    ContDiff ℝ ∞ (residual σ y θ) :=
  ((tinyD_smooth hs y).comp (smooth_dup g)).sub
    (contDiff_const.mul ((part_smooth (tinyG_smooth hs y) _).comp (smooth_dup g)))

lemma Feas.tiny_dense (hy : g.Feas y) (hw : Widths η σ) (v : g.Shared)
    (ha : Around (dup v) (Noise.width g σ)) (j : Fin g.d) :
    |transverse σ y j v| ≤ gap y
      (indexAt (dup v) (paired_dup _) (-Noise.width g σ))
      (indexAt (dup v) (paired_dup _) (Noise.width g σ)) (some (j,true)) := by
  let p := indexAt (dup v) (paired_dup _) (-Noise.width g σ)
  let n := indexAt (dup v) (paired_dup _) (Noise.width g σ)
  let i : g.Axis := some (j,true)
  let k : g.Axis := some (j,false)
  have hp := (g.ppos j).le
  have hq := sub_nonneg.mpr (g.plt j).le
  obtain ⟨hl,hu⟩ := hy.narrow_partial hw (paired_dup v) ha i
  obtain ⟨hl',hu'⟩ := hy.narrow_partial hw (paired_dup v) ha k
  have he : |transverse σ y j v| ≤ (1-(g.p j:ℝ)) * gap y p n i := by
    change |(1-(g.p j:ℝ))*part (tinyG σ y) i (dup v) -
      (g.p j:ℝ)*part (tinyG σ y) k (dup v)| ≤ _
    have ep : (1-(g.p j:ℝ))*ev (g.s p i) y = (g.p j:ℝ)*ev (g.s p k) y := hy.balance p j
    have en : (1-(g.p j:ℝ))*ev (g.s n i) y = (g.p j:ℝ)*ev (g.s n k) y := hy.balance n j
    unfold gap
    apply abs_le.mpr
    constructor
    · linarith only [ep,mul_le_mul_of_nonneg_left hl hq,mul_le_mul_of_nonneg_left hu' hp]
    linarith only [en,mul_le_mul_of_nonneg_left hu hq,mul_le_mul_of_nonneg_left hl' hp]
  exact he.trans (mul_le_of_le_one_left (sub_nonneg.mpr (hl.trans hu)) (sub_le_self _ hp))

def slopeCap (g : Mesh) (η A : ℝ) := ((1+A)/(g.minRate:ℝ)^2)/(η/8)

lemma slopeCap_pos (g : Mesh) (he : 0 < η) (ha : 1 ≤ A) : 0 < g.slopeCap η A := by
  have hp := g.minRate_pos
  unfold slopeCap
  positivity

def withinShared (g : Mesh) (η : ℝ) (u : g.Shared) :=
  ∀ j, |u j - g.center η j| ≤ η/4

structure BaseRegion (η σ A : ℝ) (y : g.Var → ℝ) (x : g.Space) (θ : Stretch) : Prop where
  widths : Widths η σ
  feas : g.Feas y
  cost : y g.obj ≤ 1
  inside : Inside x
  diag : Paired x
  mesh : g.h ≤ η/32
  ha : 1 ≤ A
  hb : (1+η)*x none + 2*η + 1 ≤ A
  hL : A ≤ g.L
  theta : 1 ≤ θ () ∧ θ () ≤ 1+η

namespace BaseRegion
variable {θ : Stretch} (h : BaseRegion η σ A y x θ)
include h

lemma noise {u : g.Shared} (hu : g.withinShared η u) :
    ∃ w : g.Noise, w.Support η σ ∧
      w.arg η 0 x = dup (centerOf η x θ + u) := by
  let w : g.Noise := ⟨θ (),u none,(fun j => u (some j)),fun _ _ => 0⟩
  have he := h.widths.he
  refine ⟨w,⟨he,h.widths.he',h.widths.hs.le,h.widths.hs',h.theta,?_,?_,?_⟩,?_⟩
  · obtain ⟨hl,hr⟩ := abs_le.mp (hu none)
    rw [center] at hl hr
    change η ≤ u none ∧ u none ≤ 2*η
    constructor <;> linarith
  · intro j
    obtain ⟨hl,hr⟩ := abs_le.mp (hu (some j))
    rw [center] at hl hr
    change η/2 ≤ u (some j) ∧ u (some j) ≤ 3*η/2
    constructor <;> linarith
  · intro j b
    simp [w]
  rw [centerOf_eq h.diag]
  ext i
  rcases i with _ | ⟨j,b⟩ <;> simp [Noise.arg,addShared,scaled,w]

lemma around {u : g.Shared} (hu : g.withinShared η u) :
    Around (dup (centerOf η x θ + u)) (Noise.width g σ) := by
  obtain ⟨w,hw,he⟩ := h.noise hu
  rw [← he]
  exact hw.band h.inside h.mesh (h.hb.trans h.hL)

lemma bound {u : g.Shared} (hu : g.withinShared η u) {r : ℝ} (hr : |r| ≤ Noise.width g σ)
    (i : g.Axis) :
    |S y i (centerOf η x θ) (u + g.shiftAll r)| ≤ g.slopeCap η A := by
  obtain ⟨w,hw,he⟩ := h.noise hu
  rw [S_translate]
  have e : indexAt (dup (centerOf η x θ + u)) (paired_dup _) r =
      indexAt (w.arg η 0 x) (w.paired η h.diag) r := by
    apply Subtype.ext
    change baseNode (translate _ r) = baseNode (translate _ r)
    rw [he]
  rw [e]
  exact hw.shifted_abs h.feas h.cost h.inside h.diag h.mesh h.ha h.hb h.hL hr i

lemma width : 0 ≤ Noise.width g σ ∧ Noise.width g σ ≤ 1 := by
  unfold Noise.width
  constructor <;> linarith only [h.widths.he,h.widths.he',h.widths.hs,h.widths.hs',h.mesh,g.h_pos]

lemma jump {u : g.Shared} (hu : g.withinShared η u) (i : g.Axis) :
    Kernel.jump (Kernel.trim (g.slopeCap η A) (S y i (centerOf η x θ)))
      (g.shiftAll (Noise.width g σ)) u =
    gap y (indexAt (dup (centerOf η x θ + u)) (paired_dup _) (-Noise.width g σ))
      (indexAt (dup (centerOf η x θ + u)) (paired_dup _) (Noise.width g σ)) i := by
  rw [Kernel.jump_trim _ (h.bound hu (by rw [abs_of_nonneg h.width.1]) i),S_jump]
  rw [show u - g.shiftAll (Noise.width g σ) = u + g.shiftAll (-Noise.width g σ) by
    ext j; simp [shiftAll,sub_eq_add_neg]]
  exact h.bound hu (by rw [abs_neg,abs_of_nonneg h.width.1]) i

end BaseRegion
end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Feas.tiny_dense
#print axioms Tight.FiniteLP.Mesh.BaseRegion.jump
