import GridCurves
import Curvature

noncomputable section
namespace Tight.FiniteLP.Mesh
open Tight.Saturation
open scoped ContDiff
variable {g : Mesh} {η σ B κ μ ε E a : ℝ} {x : g.Space}

def Hsmooth (g : Mesh) (η σ : ℝ) := smoothTable η σ g.sol true

def baseG (g : Mesh) (η σ B κ : ℝ) := addSlope κ (g.Gsmooth η σ) ∘ cut B

def Uentry (g : Mesh) (η σ B κ a : ℝ) (x : g.Space) (i j : g.Axis) :=
  p2 (g.baseG η σ B κ) i j x + a * p2 (damp B (g.Dsmooth η σ)) i j x

def mixture (g : Mesh) (η σ B a : ℝ) (x : g.Space) (i j : g.Axis) :=
  (1-a*P B (x none))*p2 (g.Gsmooth η σ) i j (cut B x) +
    a*P B (x none)*p2 (g.Hsmooth η σ) i j (cut B x)

namespace Ready
variable (h : g.Ready μ η σ B κ ε E)
include h

lemma smoothBase : ContDiff ℝ ∞ (g.baseG η σ B κ) :=
  (addSlope_smooth κ h.smoothG).comp (cut_smooth g B)

lemma part_match (hB : 0 < B) (hk : 0 < κ) (w : g.Shared) (hw : extended (dup w)) :
    damp B (g.rawL η σ κ) (dup w) = part (g.baseG η σ B κ) none (dup w) := by
  rw [h.exact_diag hB hk w hw,baseG,part_cut hB (addSlope_smooth κ h.smoothG),
    part_addSlope κ h.smoothG]
  simp [transfer,stepVec,dup]

lemma p2D (i j : g.Axis) (y : g.Space) :
    p2 (g.Dsmooth η σ) i j y =
      p2 (g.Hsmooth η σ) i j y - p2 (g.Gsmooth η σ) i j y :=
  p2_sub (h.smooth true) (h.smooth false) i j y

lemma p2base (hB : 0 < B) (i j : g.Axis) (x : g.Space) :
    p2 (g.baseG η σ B κ) i j x =
      Q B (x none) * stepVec i none * stepVec j none *
        (part (g.Gsmooth η σ) j (cut B x) + κ*stepVec j none) +
      transfer B j x * (transfer B i x * p2 (g.Gsmooth η σ) i j (cut B x)) := by
  rw [baseG,p2_cut hB (addSlope_smooth κ h.smoothG),
    p2_addSlope κ h.smoothG,part_addSlope κ h.smoothG]

lemma p2_sign (hB : 0 < B) (hx : extended x) (i j : g.Axis) :
    p2 (g.Gsmooth η σ) i j (cut B x) ≤ 0 ∧ p2 (g.Hsmooth η σ) i j (cut B x) ≤ 0 := by
  have hs (k : Bool) : p2 (smoothTable η σ g.sol k) i j (cut B x) ≤ 0 := by
    rw [p2,part_part (h.smooth k)]
    exact h.hess k _ (hx.region hB) i j
  exact ⟨hs false,hs true⟩

lemma mix_sign (hB : 0 < B) (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : extended x) (i j : g.Axis) :
    g.mixture η σ B a x i j ≤ 0 := by
  obtain ⟨hu,hv⟩ := h.p2_sign hB hx i j
  obtain ⟨hp,hp'⟩ := P_range B (x none)
  exact (Curvature.FirstPad.dense hu hv (mul_nonneg ha hp) (mul_le_one₀ ha' hp hp')).nonpos

lemma dense_entry (hB : 0 < B) (a : ℝ) (x : g.Space) (i j : Fin g.d × Bool) :
    g.Uentry η σ B κ a x (some i) (some j) =
      g.mixture η σ B a x (some i) (some j) := by
  rw [Uentry,h.p2base hB,p2_damp hB h.smoothD,h.p2D,mixture]
  simp [transfer,stepVec]
  ring

lemma mixed_entry (hB : 0 < B) (a : ℝ) (x : g.Space) (i j : g.Axis)
    (k : Fin g.d × Bool) (he : (i = none ∧ j = some k) ∨ (i = some k ∧ j = none)) :
    g.Uentry η σ B κ a x i j =
      P B (x none) * g.mixture η σ B a x i j +
        a * Q B (x none) * part (g.Dsmooth η σ) (some k) (cut B x) := by
  rw [Uentry,h.p2base hB,p2_damp hB h.smoothD,h.p2D,mixture]
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [transfer,stepVec] <;> ring

lemma pure_entry (hB : 0 < B) (a : ℝ) (x : g.Space) :
    g.Uentry η σ B κ a x none none =
      P B (x none)^2 * g.mixture η σ B a x none none +
      Q B (x none) * (part (g.Gsmooth η σ) none (cut B x) + κ) +
      3*a*P B (x none)*Q B (x none)*part (g.Dsmooth η σ) none (cut B x) +
      a*R B (x none)*g.Dsmooth η σ (cut B x) := by
  rw [Uentry,h.p2base hB,p2_damp hB h.smoothD,h.p2D,mixture]
  simp [transfer,stepVec]
  ring

end Ready
end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Ready.part_match
#print axioms Tight.FiniteLP.Mesh.Ready.mixed_entry
#print axioms Tight.FiniteLP.Mesh.Ready.pure_entry
