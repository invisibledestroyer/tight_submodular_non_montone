import GridDR
import Mathlib.Topology.LocallyFinite
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! 插值在整个闭盒上的连续性和单元延拓的微分公式。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open Function Set Filter Topology
variable {g : Mesh}

def piece (a : g.Node) (F : g.Node → ℝ) (t : g.Space) :=
  sweep a t F g.axes g.origin.val

lemma diff_sweep (a : g.Node) (F : g.Node → ℝ) (l : List g.Axis) (x : g.Node) :
    Differentiable ℝ (fun t : g.Space => sweep a t F l x) := by
  induction l generalizing x with
  | nil => exact differentiable_const _
  | cons i l ih =>
    have hf : Differentiable ℝ (fun t : g.Space => frac a t i) :=
      (differentiable_const _ |>.mul (differentiable_apply i)).sub (differentiable_const _)
    exact (((differentiable_const (1:ℝ)).sub hf).mul (ih _)).add (hf.mul (ih _))

lemma diff_piece (a : g.Node) (F : g.Node → ℝ) : Differentiable ℝ (piece a F) :=
  diff_sweep a F _ _

lemma closed_cell (a : g.Node) : IsClosed {t | Cell a t} := by
  unfold Cell
  rw [setOf_forall]
  apply isClosed_iInter
  intro i
  by_cases h : g.edge a i
  · have hc : Continuous (fun t : g.Space => frac a t i) :=
      (continuous_const.mul (continuous_apply i)).sub continuous_const
    simp only [h,true_and]
    exact isClosed_Icc.preimage hc
  simp [h]

lemma interp_cont (F : g.Node → ℝ) : ContinuousOn (interp F) {t | Inside t} := by
  let C := fun a : g.Node => {t | Cell a t}
  have hu : {t : g.Space | Inside t} = ⋃ a, C a := by
    ext t
    exact ⟨fun h => mem_iUnion.mpr ⟨_,Inside.cell h⟩, fun h => by
      obtain ⟨a,ha⟩ := mem_iUnion.mp h
      exact Cell.inside ha⟩
  rw [hu]
  apply (locallyFinite_of_finite C).continuousOn_iUnion closed_cell
  intro a
  exact (diff_piece a F).continuous.continuousOn.congr (fun _ h => Cell.interp_eq h F)

lemma piece_update (a : g.Node) (t : g.Space) (F : g.Node → ℝ) (i : g.Axis) (r : ℝ) :
    piece a F (update t i r) = mix (g.m * r - (a i).val)
      (sweep a t F (g.axes.erase i) (update g.origin.val i (a i)))
      (sweep a t F (g.axes.erase i) (update g.origin.val i (g.step a i i))) := by
  rw [piece,sweep_perm a _ F (List.perm_cons_erase (show i ∈ g.axes from
    Encodable.mem_sortedUniv _)),sweep,frac,update_self]
  rw [sweep_shift _ _ _ _ _ (axis_out i),sweep_shift _ _ _ _ _ (axis_out i)]

lemma piece_axis (a : g.Node) (t : g.Space) (F : g.Node → ℝ) (i : g.Axis) :
    fderiv ℝ (piece a F) t (Pi.single i 1) = partialCell a t F i := by
  let u := sweep a t F (g.axes.erase i) (update g.origin.val i (a i))
  let v := sweep a t F (g.axes.erase i) (update g.origin.val i (g.step a i i))
  have hd : HasDerivAt (fun r : ℝ => g.m * r - (a i).val) (g.m : ℝ) (t i) := by
    simpa using (((hasDerivAt_id' (t i)).const_mul (g.m : ℝ)).sub_const ((a i).val : ℝ))
  have hm : HasDerivAt (fun r => piece a F (update t i r)) (partialCell a t F i) (t i) := by
    simp_rw [piece_update]
    unfold partialCell
    rw [sweep_slope _ _ _ _ (axis_out i)]
    apply (((hd.const_sub 1).mul_const u).add (hd.mul_const v)).congr_deriv
    change _ = (g.m : ℝ) * (v - u)
    ring
  have hs : HasDerivAt (fun r => update t i r) (Pi.single i (1:ℝ)) (t i) := by
    have e : (fun r => update t i r) = fun r : ℝ => t + (r - t i) • (Pi.single i (1:ℝ) : g.Space) := by
      funext r j
      by_cases h : j = i
      · subst j
        simp
      simp [update_of_ne h,Pi.single_eq_of_ne h]
    rw [e]
    simpa using ((((hasDerivAt_id' (t i)).sub_const (t i)).smul_const
      (Pi.single i (1:ℝ) : g.Space)).const_add t)
  have hx := ((diff_piece a F) (update t i (t i))).hasFDerivAt.comp_hasDerivAt (t i) hs
  rw [update_eq_self] at hx
  exact hx.unique hm

lemma piece_linear (a : g.Node) (t d : g.Space) (F : g.Node → ℝ) :
    fderiv ℝ (piece a F) t d = ∑ i, d i * partialCell a t F i := by
  have e : d = ∑ i, d i • (Pi.single i (1:ℝ) : g.Space) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  calc
    _ = fderiv ℝ (piece a F) t (∑ i, d i • (Pi.single i (1:ℝ) : g.Space)) := by rw [← e]
    _ = _ := by simp only [map_sum,map_smul,piece_axis,smul_eq_mul]

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.interp_cont
#print axioms Tight.FiniteLP.Mesh.piece_linear
