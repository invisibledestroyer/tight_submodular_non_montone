import GridInterp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! 单坐标插值导数及 (8.9) 对所有单元的估计。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open Function Filter Topology
variable {g : Mesh} {a : g.Node} {t : g.Space} {i : g.Axis} {l : List g.Axis}

lemma axis_out (i : g.Axis) : i ∉ g.axes.erase i :=
  (Encodable.sortedUniv_nodup g.Axis).not_mem_erase

lemma axis_rest {j : g.Axis} (h : j ∉ g.axes.erase i) : j = i := by
  by_contra ne
  apply h
  rw [List.mem_erase_of_ne ne]
  exact Encodable.mem_sortedUniv _

lemma sweep_shift (a : g.Node) (t : g.Space) (F : g.Node → ℝ) (x : g.Node)
    (r : ℝ) (h : i ∉ l) : sweep a (update t i r) F l x = sweep a t F l x := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at h
    simp only [sweep,frac,update_of_ne (Ne.symm h.1),ih _ h.2]

def partialCell (a : g.Node) (t : g.Space) (F : g.Node → ℝ) (i : g.Axis) : ℝ :=
  sweep a t (fun v => g.m * (F (g.step v i) - F v)) (g.axes.erase i)
    (update g.origin.val i (a i))

lemma sweep_slope (a : g.Node) (t : g.Space) (F : g.Node → ℝ) (x : g.Node)
    (h : i ∉ l) :
    sweep a t (fun v => g.m * (F (g.step v i) - F v)) l (update x i (a i)) =
    g.m * (sweep a t F l (update x i (g.step a i i)) - sweep a t F l (update x i (a i))) := by
  induction l generalizing x with
  | nil =>
    simp [sweep,step,update_idem]
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at h
    simp only [sweep,update_comm h.1,ih _ h.2,mix]
    ring

lemma Cell.interp_update (h : Cell a t) (F : g.Node → ℝ)
    (r : ℝ) (hr : 0 ≤ g.m * r - (a i).val) (hr' : g.m * r - (a i).val ≤ 1) :
    interp F (update t i r) =
    mix (g.m * r - (a i).val)
      (sweep a t F (g.axes.erase i) (update g.origin.val i (a i)))
      (sweep a t F (g.axes.erase i) (update g.origin.val i (g.step a i i))) := by
  have hc : Cell a (update t i r) := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [frac] using And.intro (h i).1 (And.intro hr hr')
    simpa [frac,update_of_ne hj] using h j
  rw [hc.interp_eq,sweep_perm a _ F (List.perm_cons_erase (show i ∈ g.axes from
    Encodable.mem_sortedUniv _)),sweep,frac,update_self]
  rw [sweep_shift _ _ _ _ _ (axis_out i),sweep_shift _ _ _ _ _ (axis_out i)]

lemma Cell.deriv (h : Cell a t) (F : g.Node → ℝ)
    (hl : 0 < frac a t i) (hu : frac a t i < 1) :
    HasDerivAt (fun r => interp F (update t i r)) (partialCell a t F i) (t i) := by
  let u := sweep a t F (g.axes.erase i) (update g.origin.val i (a i))
  let v := sweep a t F (g.axes.erase i) (update g.origin.val i (g.step a i i))
  have hd : HasDerivAt (fun r : ℝ => g.m * r - (a i).val) (g.m : ℝ) (t i) := by
    simpa using (((hasDerivAt_id' (t i)).const_mul (g.m : ℝ)).sub_const ((a i).val : ℝ))
  have hm : HasDerivAt (fun r : ℝ => mix (g.m * r - (a i).val) u v)
      (partialCell a t F i) (t i) := by
    unfold partialCell
    rw [sweep_slope _ _ _ _ (axis_out i)]
    apply (((hd.const_sub 1).mul_const u).add (hd.mul_const v)).congr_deriv
    change _ = (g.m : ℝ) * (v - u)
    ring
  apply hm.congr_of_eventuallyEq
  have hlo := hd.continuousAt.eventually (lt_mem_nhds hl)
  have hhi := hd.continuousAt.eventually (gt_mem_nhds hu)
  filter_upwards [hlo,hhi] with r hr hr'
  exact h.interp_update (i := i) F r
    (le_of_lt hr) (le_of_lt hr')

lemma partial_between (h : Cell a t) (F : g.Node → ℝ) {lo hi : ℝ}
    (he : ∀ v, Vertex a v → v i = a i →
      lo ≤ g.m * (F (g.step v i) - F v) ∧ g.m * (F (g.step v i) - F v) ≤ hi) :
    lo ≤ partialCell a t F i ∧ partialCell a t F i ≤ hi := by
  let x := update g.origin.val i (a i)
  have hx : ∀ j, j ∉ g.axes.erase i → x j = a j ∨ x j = g.step a j j := by
    intro j hj
    obtain rfl := axis_rest hj
    simp [x]
  have hs (v : g.Node) (hv : Vertex a v) (heq : ∀ j, j ∉ g.axes.erase i → v j = x j) :=
    he v hv (by simpa [x] using heq i (axis_out i))
  exact ⟨(sweep_const a t (g.axes.erase i) x lo).ge.trans
      (sweep_le h hx (fun v hv eq => (hs v hv eq).1)),
    (sweep_le h hx (fun v hv eq => (hs v hv eq).2)).trans
      (sweep_const a t (g.axes.erase i) x hi).le⟩

/-- (8.9) 对单元偏导的夹逼，也适用于单侧斜率。 -/
lemma Feas.partial_bracket {y : g.Var → ℝ} (hy : g.Feas y) (h : Cell a t)
    {p v n : g.Diag} (hpv : p.val ≤ v.val) (hvn : v.val ≤ n.val)
    (hpi : p.val i < v.val i) (hni : v.val i < n.val i) (hpa : p.val ≤ a)
    (han : ∀ j, g.step a j j ≤ n.val j) :
    |partialCell a t (fun z => ev (g.U false z) y) i - ev (g.s v i) y| ≤
      ev (g.s p i) y - ev (g.s n i) y := by
  let k := ev (g.s p i) y - ev (g.s n i) y
  have hh := partial_between (i := i) h (fun z => ev (g.U false z) y)
    (lo := ev (g.s v i) y - k) (hi := ev (g.s v i) y + k) (by
      intro z hz hi
      have hza : a ≤ z := by
        intro j
        rcases hz j with e | e
        · rw [e]
        rw [e]
        exact (lt_step (h j).1).le j
      have hzn : z ≤ n.val := by
        intro j
        rcases hz j with e | e
        · rw [e]
          exact ((lt_step (h j).1).le j).trans (han j)
        rw [e]
        exact han j
      have hzi : z i < n.val i := by
        rw [hi]
        apply lt_of_lt_of_le _ (han i)
        exact Fin.lt_def.mpr (by rw [step_at (h i).1]; omega)
      have hb := abs_le.mp (hy.bracket hpv hvn hpi hni (hpa.trans hza) hzn hzi)
      rw [← ev_slope]
      unfold k
      constructor <;> linarith only [hb.1,hb.2])
  change |_ - _| ≤ k
  exact abs_le.mpr ⟨by linarith only [hh.1], by linarith only [hh.2]⟩

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Cell.deriv
#print axioms Tight.FiniteLP.Mesh.Feas.partial_bracket
