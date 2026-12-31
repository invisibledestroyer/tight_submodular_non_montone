import GridCut

noncomputable section
namespace Tight.Saturation
open Real
open scoped ContDiff

lemma join_deriv {s t : ℝ → ℝ} {a u v κ : ℝ} (hk : 0 < κ)
    (hs : HasDerivAt s u a) (ht : HasDerivAt t v a) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧
      HasDerivAt (fun x => join κ (s x) (t x)) ((1-w)*u + w*v) a := by
  let w := smoothTransition ((t a-s a)/κ+1/2)
  refine ⟨w,smoothTransition.nonneg _,smoothTransition.le_one _,?_⟩
  have h := (((ht.sub hs).div_const κ).add_const (1/2))
  apply (hs.add (((hinge_deriv _).comp a h).const_mul κ)).congr_deriv
  change u+κ*(w*((v-u)/κ)) = _
  field_simp
  <;> ring

end Tight.Saturation
namespace Tight.FiniteLP.Mesh
open Tight.Saturation
open scoped ContDiff
variable {g : Mesh} {η σ B κ μ ε E : ℝ} {F G : g.Space → ℝ}

def blend (κ : ℝ) (F G : g.Space → ℝ) (x : g.Space) :=
  Saturation.join κ (F x) (G x + κ)

lemma blend_smooth (κ : ℝ) (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (blend κ F G) := by
  unfold blend Saturation.join
  fun_prop

lemma blend_sign (hk : 0 < κ) (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (i : g.Axis) (x : g.Space) (hf' : part F i x ≤ 0) (hg' : part G i x ≤ 0) :
    part (blend κ F G) i x ≤ 0 := by
  obtain ⟨w,hw,hw',hw''⟩ := join_deriv hk (part_axis hf x i) ((part_axis hg x i).add_const κ)
  rw [(part_axis (blend_smooth κ hf hg) x i).unique hw'']
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw') hf')
    (mul_nonpos_of_nonneg_of_nonpos hw hg')

def rawL (g : Mesh) (η σ κ : ℝ) :=
  blend κ (g.Dsmooth η σ) (part (g.Gsmooth η σ) none)

def extended (x : g.Space) : Prop :=
  0 ≤ x none ∧ ∀ j b, 0 ≤ x (some (j,b)) ∧ x (some (j,b)) ≤ 1

lemma extended.region {x : g.Space} (hx : extended x) (hB : 0 < B) : g.region B (cut B x) :=
  ⟨(ψ_range hB hx.1).1,(ψ_range hB hx.1).2.trans (by linarith),hx.2⟩

lemma cut_dup (B : ℝ) (w : g.Shared) :
    cut B (dup w) = dup (Function.update w none (ψ B (w none))) := by
  funext i
  rcases i with _ | ⟨j,b⟩ <;> simp [dup,cut]

namespace Ready
variable (h : g.Ready μ η σ B κ ε E)
include h

lemma smoothG : ContDiff ℝ ∞ (g.Gsmooth η σ) := h.smooth false
lemma smoothL : ContDiff ℝ ∞ (g.rawL η σ κ) :=
  blend_smooth κ h.smoothD (part_smooth h.smoothG none)

lemma L_ge (hk : 0 < κ) (x : g.Space) : g.Dsmooth η σ x ≤ g.rawL η σ κ x :=
  (join_ge hk _ _).1

lemma L_part (hk : 0 < κ) (x : g.Space) (hx : g.region B x) (i : g.Axis) :
    part (g.rawL η σ κ) i x ≤ 0 := by
  apply blend_sign hk h.smoothD (part_smooth h.smoothG none) i x (h.d_part _ _)
  rw [part_part h.smoothG]
  exact h.hess false x hx i none

lemma d₀_ell (hB : 0 < B) (hk : 0 < κ) (x : g.Space) (hx : extended x) :
    0 ≤ damp B (g.Dsmooth η σ) x ∧
    damp B (g.Dsmooth η σ) x ≤ damp B (g.rawL η σ κ) x ∧
    ∀ i, part (damp B (g.Dsmooth η σ)) i x ≤ 0 ∧
      part (damp B (g.rawL η σ κ)) i x ≤ 0 := by
  have hn := h.d_nn (cut B x)
  have hl := h.L_ge hk (cut B x)
  exact ⟨mul_nonneg (P_range _ _).1 hn,mul_le_mul_of_nonneg_left hl (P_range _ _).1,
    fun i => ⟨damp_sign hB h.smoothD i x hn (h.d_part _ _),
      damp_sign hB h.smoothL i x (hn.trans hl) (h.L_part hk _ (hx.region hB) _)⟩⟩

lemma exact_diag (hB : 0 < B) (hk : 0 < κ) (w : g.Shared) (hw : extended (dup w)) :
    damp B (g.rawL η σ κ) (dup w) =
      P B (w none) * (part (g.Gsmooth η σ) none (cut B (dup w)) + κ) := by
  have hreg := hw.region hB
  unfold damp rawL blend
  rw [cut_dup] at hreg ⊢
  have hm := h.match_b _ hreg
  apply congrArg (P B (w none) * ·)
  apply join_eq hk
  linarith only [hm]

end Ready
end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Ready.d₀_ell
#print axioms Tight.FiniteLP.Mesh.Ready.exact_diag
