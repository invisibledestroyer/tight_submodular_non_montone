import Mathlib.Analysis.Calculus.Deriv.Prod
import GridDensities
import SmoothCutoff

noncomputable section
namespace Tight.FiniteLP.Mesh
open Tight.Saturation
open scoped ContDiff
variable {g : Mesh} {B κ : ℝ} {F G : g.Space → ℝ}

lemma part_add (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) (i : g.Axis) (x : g.Space) :
    part (F+G) i x = part F i x + part G i x :=
  (part_axis (hf.add hg) x i).unique ((part_axis hf x i).add (part_axis hg x i))

lemma part_sub (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) (i : g.Axis) (x : g.Space) :
    part (F-G) i x = part F i x - part G i x :=
  (part_axis (hf.sub hg) x i).unique ((part_axis hf x i).sub (part_axis hg x i))

lemma part_mul (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) (i : g.Axis) (x : g.Space) :
    part (F*G) i x = part F i x * G x + F x * part G i x := by
  have h := (part_axis (hf.mul hg) x i).unique ((part_axis hf x i).mul (part_axis hg x i))
  simpa only [zero_smul,add_zero] using h

lemma scalar_axis {f : ℝ → ℝ} {v : ℝ} (x : g.Space)
    (hf : HasDerivAt f v (x none)) (i : g.Axis) :
    HasDerivAt (fun t : ℝ => f ((x + t • stepVec i) none)) (v * stepVec i none) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).mul_const (stepVec i none)).const_add (x none)
  have h' : HasDerivAt f v (x none + 0 * stepVec i none) := by simpa using hf
  simpa only [Function.comp_def,one_mul] using h'.comp (0:ℝ) h

lemma part_scalar {f : ℝ → ℝ} {v : ℝ} (hf : ContDiff ℝ ∞ f) (x : g.Space)
    (hd : HasDerivAt f v (x none)) (i : g.Axis) :
    part (fun y : g.Space => f (y none)) i x = v * stepVec i none :=
  (part_axis (hf.comp (contDiff_apply ℝ ℝ none)) x i).unique (scalar_axis x hd i)

def cut (B : ℝ) (x : g.Space) : g.Space
  | none => ψ B (x none)
  | some j => x (some j)

def transfer (B : ℝ) (i : g.Axis) (x : g.Space) :=
  if i = none then P B (x none) else 1

lemma transfer_range (B : ℝ) (i : g.Axis) (x : g.Space) :
    0 ≤ transfer B i x ∧ transfer B i x ≤ 1 := by
  unfold transfer
  split
  · exact P_range _ _
  exact ⟨zero_le_one,le_rfl⟩

lemma cut_smooth (g : Mesh) (B : ℝ) : ContDiff ℝ ∞ (cut (g := g) B) := by
  apply contDiff_pi.mpr
  rintro (_ | j)
  · exact (ψ_smooth B).comp (contDiff_apply ℝ ℝ none)
  exact contDiff_apply ℝ ℝ (some j)

lemma cut_axis (hB : 0 < B) (i : g.Axis) (x : g.Space) :
    HasDerivAt (fun t : ℝ => cut B (x+t • stepVec i)) (transfer B i x • stepVec i) 0 := by
  apply hasDerivAt_pi.mpr
  rintro (_ | j)
  · have h := scalar_axis x (ψ_deriv hB _) i
    cases i <;> simpa [cut,transfer,stepVec] using h
  · have h := ((hasDerivAt_id' (0:ℝ)).mul_const (stepVec i (some j))).const_add (x (some j))
    cases i <;> simpa [cut,transfer,stepVec] using h

lemma part_cut (hB : 0 < B) (hf : ContDiff ℝ ∞ F) (i : g.Axis) (x : g.Space) :
    part (F ∘ cut B) i x = transfer B i x * part F i (cut B x) := by
  have h := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) (cut_axis hB i x)
  apply (part_axis (hf.comp (cut_smooth g B)) x i).unique
  simpa only [Function.comp_def,map_smul,smul_eq_mul,part,zero_smul,add_zero] using h

def damp (B : ℝ) (F : g.Space → ℝ) (x : g.Space) := P B (x none) * F (cut B x)

lemma damp_smooth (B : ℝ) (hf : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (damp B F) :=
  ((P_smooth B).comp (contDiff_apply ℝ ℝ none)).mul (hf.comp (cut_smooth g B))

lemma part_damp (hB : 0 < B) (hf : ContDiff ℝ ∞ F) (i : g.Axis) (x : g.Space) :
    part (damp B F) i x = Q B (x none) * stepVec i none * F (cut B x) +
      P B (x none) * (transfer B i x * part F i (cut B x)) := by
  change part ((fun y : g.Space => P B (y none)) * (F ∘ cut B)) i x = _
  have hp : ContDiff ℝ ∞ (fun y : g.Space => P B (y none)) :=
    (P_smooth B).comp (contDiff_apply ℝ ℝ none)
  rw [part_mul hp (hf.comp (cut_smooth g B)),
    part_cut hB hf,part_scalar (P_smooth B) x (P_deriv B _) i]
  rfl

lemma damp_sign (hB : 0 < B) (hf : ContDiff ℝ ∞ F) (i : g.Axis) (x : g.Space)
    (hn : 0 ≤ F (cut B x)) (hd : part F i (cut B x) ≤ 0) : part (damp B F) i x ≤ 0 := by
  rw [part_damp hB hf]
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (Q_sign hB _) (stepVec_range i none).1) hn)
    (mul_nonpos_of_nonneg_of_nonpos (P_range _ _).1
      (mul_nonpos_of_nonneg_of_nonpos (transfer_range B i x).1 hd))

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.part_cut
#print axioms Tight.FiniteLP.Mesh.damp_sign
