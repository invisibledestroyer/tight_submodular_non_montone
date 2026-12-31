import GridAxis

/-! 第 (8.8) 第一项和 (9.2) 的第二项。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open MeasureTheory
open scoped ContDiff

variable {g : Mesh} {x : g.Space} {η σ A C κ : ℝ} {y : g.Var → ℝ}

lemma theta_range {θ : Stretch} (_he : 0 < η) (ht : ∀ i, |θ i - middle η i| < η/2) :
    1 ≤ θ () ∧ θ () ≤ 1+η := by
  obtain ⟨hl,hu⟩ := abs_lt.mp (ht ())
  rw [middle] at hl hu
  constructor <;> linarith

def firstMean (η σ : ℝ) (y : g.Var → ℝ) (i : g.Axis) (x : g.Space) (θ : Stretch) :=
  Kernel.mean (g.center η) (η/4) (fun u => part (tinyG σ y) i (addShared (scaled η x θ) u))

lemma Widths.first_cont (h : Widths η σ) (y : g.Var → ℝ) (i : g.Axis) (x : g.Space) :
    Continuous (firstMean η σ y i x) := by
  let F := extend (fun z => ev (g.U false z) y)
  have he : firstMean η σ y i x = fun θ => part (alongPairs η σ F) i (scaled η x θ) :=
    funext fun θ => (h.pairs_axis (extend_cont _) (scaled η x θ) i).symm
  rw [he]
  exact (part_smooth (pairs_smooth h.he h.hs (extend_cont _)) _).continuous.comp (contScaled x η)

lemma shared_part_cont (hs : 0 < σ) (y : g.Var → ℝ) (i : g.Axis) (x : g.Space) :
    Continuous (fun u => part (tinyG σ y) i (addShared x u)) :=
  (part_smooth (tinyG_smooth hs y) i).continuous.comp (contShared x)

lemma Feas.diagonal_residual (hy : g.Feas y) (hw : Widths η σ) (h1 : y g.obj ≤ 1)
    (hx : Inside x) (hd : Paired x) (hm : g.h ≤ η/32) (ha : 1 ≤ A)
    (hb : (1+η)*x none+2*η+1 ≤ A) (hL : A ≤ g.L)
    (hc : Kernel.JumpCost (Kernel.density (g.center η) (η/4)) C) :
    diffTable η σ y x - part (smoothTable η σ y false) none x ≤
      C * g.slopeCap η A * Noise.width g σ := by
  unfold diffTable
  rw [Pi.sub_apply,hw.diff,hw.smooth_axis]
  let F := extend (fun v => ev (g.D v) y)
  let p := fun θ => alongPairs η σ F (scaled η x θ)
  let q := fun θ => θ () * firstMean η σ y none x θ
  have hp : Continuous p :=
    (pairs_smooth hw.he hw.hs (extend_cont _)).continuous.comp (contScaled x η)
  have hq : Continuous q := (continuous_apply ()).mul (hw.first_cont y none x)
  change Kernel.mean (middle η) (η/2) p - Kernel.mean (middle η) (η/2) q ≤ _
  apply Kernel.mean_drop (half_pos hw.he) hp hq
  intro θ ht
  have hr : BaseRegion η σ A y x θ :=
    ⟨hw,hy,h1,hx,hd,hm,ha,hb,hL,theta_range hw.he ht⟩
  let a := scaled η x θ
  have he : Kernel.mean (g.center η) (η/4) (fun u => residual σ y θ (centerOf η x θ + u)) =
      p θ - q θ := by
    simp only [residual,centerOf_eq hd]
    have hD : Continuous (fun u => tinyD σ y (addShared a u)) := narrow_cont hw.hs (extend_cont _) a
    have hG : Continuous (fun u => θ () * part (tinyG σ y) none (addShared a u)) :=
      continuous_const.mul (shared_part_cont hw.hs y none a)
    refine (Kernel.mean_sub (g.center η) (show 0 < η/4 by linarith only [hw.he]) hD hG).trans ?_
    rw [Kernel.mean_mul]
    rfl
  rw [← he]
  exact hr.residual_bound hc

lemma Feas.diagonal_kappa (hy : g.Feas y) (hw : Widths η σ) (h1 : y g.obj ≤ 1)
    (hx : Inside x) (hd : Paired x) (hm : g.h ≤ η/32) (ha : 1 ≤ A)
    (hb : (1+η)*x none+2*η+1 ≤ A) (hL : A ≤ g.L)
    (hc : Kernel.JumpCost (Kernel.density (g.center η) (η/4)) C)
    (hk : C * g.slopeCap η A * (σ + 2*g.h) ≤ κ/2) :
    diffTable η σ y x ≤ part (smoothTable η σ y false) none x + κ/2 := by
  exact sub_le_iff_le_add'.mp ((hy.diagonal_residual hw h1 hx hd hm ha hb hL hc).trans hk)

lemma density_cost (d : ℕ) (he : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Mesh, g.d = d →
      Kernel.JumpCost (Kernel.density (g.center η) (η/4)) C := by
  let c : Option (Fin d) → ℝ := fun i => match i with
    | none => 3*η/2
    | some _ => η
  have hk := Kernel.regular (Kernel.compact c (show 0 < η/4 by positivity)) (Kernel.smooth c _)
  obtain ⟨C,hc⟩ := hk.jump_cost
  refine ⟨C,hc.1,?_⟩
  intro g eg
  subst d
  rw [show g.center η = c from by funext i; cases i <;> rfl]
  exact hc

end Tight.FiniteLP.Mesh

#print axioms Tight.FiniteLP.Mesh.Feas.diagonal_residual
#print axioms Tight.FiniteLP.Mesh.Feas.diagonal_kappa
#print axioms Tight.FiniteLP.Mesh.density_cost
