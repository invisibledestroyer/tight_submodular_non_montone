import GridTranslate

/-! 第 (8.8) 式的逐点被积函数估计。稀疏和稠密方向使用同一组平移。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
variable {g : Mesh} {x : g.Space} {y : g.Var → ℝ}
  {η σ : ℝ} {w : g.Noise}

def gPartial (y : g.Var → ℝ) (t : g.Space) (i : g.Axis) :=
  partialCell (baseNode t) t (fun z => ev (g.U false z) y) i

def tilt (y : g.Var → ℝ) (t : g.Space) (j : Fin g.d) : ℝ :=
  (1-(g.p j:ℝ))*gPartial y t (some (j,true)) - g.p j*gPartial y t (some (j,false))

def gap (y : g.Var → ℝ) (p n : g.Diag) (i : g.Axis) : ℝ :=
  ev (g.s p i) y - ev (g.s n i) y

lemma Sandwich.dense {p v n : g.Diag} {z : g.Space} (h : Sandwich p v n (baseNode z))
    (hy : g.Feas y) (hz : Inside z) (j : Fin g.d) :
    |tilt y z j| ≤ (1-(g.p j:ℝ))*gap y p n (some (j,true)) +
      g.p j * gap y p n (some (j,false)) := by
  have hp := (g.ppos j).le
  have hq := sub_nonneg.mpr (g.plt j).le
  have he := hy.balance v j
  have e : tilt y z j =
      (1-(g.p j:ℝ))*(gPartial y z (some (j,true))-ev (g.s v (some (j,true))) y) -
      g.p j*(gPartial y z (some (j,false))-ev (g.s v (some (j,false))) y) := by
    unfold tilt
    linarith only [he]
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hq,abs_of_nonneg hp]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.error hy hz.cell _) hq)
    (mul_le_mul_of_nonneg_left (h.error hy hz.cell _) hp)

namespace Noise

lemma paired (w : g.Noise) (η : ℝ) (hx : Paired x) : Paired (w.arg η 0 x) := by
  intro j
  simp [arg,hx j]

def width (g : Mesh) (σ : ℝ) := σ + 2*g.h

namespace Support
variable (hw : w.Support η σ)
include hw

lemma center (hx : Inside x) (j : Fin g.d) (b : Bool) :
    η/2 ≤ w.arg η 0 x (some (j,b)) ∧ w.arg η 0 x (some (j,b)) ≤ 1-η/2 := by
  have hc : 0 ≤ 1-2*η := by linarith only [hw.small]
  simp only [arg,zero_mul,add_zero]
  exact ⟨le_add_of_nonneg_of_le (mul_nonneg hc (hx _).1) (hw.pair j).1,
    by linarith only [(hw.pair j).2,mul_le_of_le_one_right hc (hx.dense j b)]⟩

lemma side_dist (x : g.Space) (i : g.Axis) : |w.arg η σ x i - w.arg η 0 x i| ≤ σ := by
  rcases i with _ | ⟨j,b⟩
  · simpa [arg] using hw.hσ
  simpa only [arg,zero_mul,add_zero,add_sub_cancel_left] using abs_le.mpr (hw.offset j b)

lemma band (hx : Inside x) (hm : g.h ≤ η/32)
    (hb : (1+η)*x none + 2*η + 1 ≤ g.L) : Around (w.arg η 0 x) (width g σ) := by
  have h₁ : width g σ ≤ η/2 := by unfold width; linarith only [hw.hη,hw.narrow,hm]
  rintro (_ | ⟨j,b⟩)
  · have hs := hw.sparse hx
    rw [sparse_wall]
    change width g σ ≤ w.arg η σ x none ∧ w.arg η σ x none + width g σ ≤ g.L
    constructor <;> linarith only [h₁,hw.hη,hw.small,hs.1,hs.2,hb]
  rw [dense_wall]
  exact ⟨h₁.trans (hw.center hx j b).1,by linarith only [h₁,(hw.center hx j b).2]⟩

lemma estimates (hy : g.Feas y) (hx : Inside x) (hd : Paired x)
    (hm : g.h ≤ η/32) (hb : (1+η)*x none + 2*η + 1 ≤ g.L) :
    let t := w.arg η 0 x
    let z := w.arg η σ x
    let p := indexAt t (w.paired η hd) (-(width g σ))
    let n := indexAt t (w.paired η hd) (width g σ)
    (interp (fun v => ev (g.D v) y) z - w.θ * gPartial y z none ≤ gap y p n none) ∧
    ∀ j : Fin g.d, |(1-2*η) * tilt y z j| ≤
      (1-(g.p j:ℝ))*gap y p n (some (j,true)) + g.p j * gap y p n (some (j,false)) := by
  have hz := hw.inside hx ((hw.sparse hx).2.trans (by linarith only [hb]))
  have hs := sandwich (w.paired η hd) (hw.band hx hm hb) hw.hσ le_rfl (hw.side_dist x) hz.cell
  refine ⟨hs.sparse hy hz.cell hw.theta.1, fun j => ?_⟩
  rw [abs_mul,abs_of_nonneg (by linarith only [hw.small] : 0 ≤ 1-2*η)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hw.hη])).trans (hs.dense hy hz j)

end Support
end Noise
end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Noise.Support.estimates
