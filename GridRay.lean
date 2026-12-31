import GridDifferential

/-! 沿非负方向在每点取右导数，直接推得闭线段上的凹性。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open Filter Topology Set
variable {g : Mesh} {t u : g.Space} {x : ℝ}

def segment (t u : g.Space) (r : ℝ) : g.Space := t + r • (u - t)

@[simp] lemma segment_zero (t u : g.Space) : segment t u 0 = t := by simp [segment]
@[simp] lemma segment_one (t u : g.Space) : segment t u 1 = u := by simp [segment]

lemma segment_deriv (t u : g.Space) (r : ℝ) :
    HasDerivAt (segment t u) (u - t) r := by
  simpa only [one_smul] using (((hasDerivAt_id' r).smul_const (u-t)).const_add t)

lemma segment_mono (h : t ≤ u) : Monotone (segment t u) := by
  intro r s hrs i
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hrs (sub_nonneg.mpr (h i)))

lemma segment_in (ht : Inside t) (hu : Inside u) (h : t ≤ u) (hx : x ∈ Icc (0:ℝ) 1) :
    Inside (segment t u x) := by
  have hl := segment_mono h hx.1
  have hr := segment_mono h hx.2
  rw [segment_zero] at hl
  rw [segment_one] at hr
  exact fun i => ⟨(ht i).1.trans (hl i),
    (mul_le_mul_of_nonneg_left (hr i) g.mpos.le).trans (hu i).2⟩

lemma cell_right (ht : Inside t) (hu : Inside u) (h : t ≤ u) (hx : x ∈ Ico (0:ℝ) 1) :
    ∀ᶠ r in 𝓝[≥] x, Cell (baseNode (segment t u x)) (segment t u r) := by
  let a := baseNode (segment t u x)
  have hc : Cell a (segment t u x) := (segment_in ht hu h ⟨hx.1,hx.2.le⟩).cell
  unfold Cell
  apply eventually_all.mpr
  intro i
  have he : ∀ᶠ r in 𝓝[≥] x, frac a (segment t u r) i ≤ 1 := by
    by_cases hlast : g.cap i - 1 ≤ ⌊(g.m : ℝ) * segment t u x i⌋₊
    · have e : (a i).val = g.cap i - 1 := min_eq_right hlast
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx.2)]
        with r hl hr
      have hz := (segment_in ht hu h (x := r) ⟨hx.1.trans hl,le_of_lt hr⟩ i).2
      unfold frac
      rw [e,Nat.cast_sub (cap_pos i),Nat.cast_one]
      linarith only [hz]
    have e : (a i).val = ⌊(g.m : ℝ) * segment t u x i⌋₊ := min_eq_left (le_of_not_ge hlast)
    have hf : frac a (segment t u x) i < 1 := by
      rw [frac,e]
      linarith only [Nat.lt_floor_add_one ((g.m : ℝ) * segment t u x i)]
    have hd : ContinuousAt (fun r => frac a (segment t u r) i) x :=
      (continuousAt_const.mul ((continuous_apply i).continuousAt.comp
        (segment_deriv t u x).continuousAt)).sub continuousAt_const
    exact (hd.continuousWithinAt.eventually (gt_mem_nhds hf)).mono fun _ h' => le_of_lt h'
  filter_upwards [self_mem_nhdsWithin, he] with r hr hr'
  exact ⟨(hc i).1,(hc i).2.1.trans (sub_le_sub
    (mul_le_mul_of_nonneg_left (segment_mono h (show x ≤ r from hr) i) g.mpos.le) le_rfl),hr'⟩

def raySlope (F : g.Node → ℝ) (t u : g.Space) (x : ℝ) : ℝ :=
  ∑ i, (u i - t i) * partialCell (baseNode (segment t u x)) (segment t u x) F i

lemma ray_right (F : g.Node → ℝ) (ht : Inside t) (hu : Inside u) (h : t ≤ u)
    (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt (fun r => interp F (segment t u r)) (raySlope F t u x) (Ici x) x := by
  let a := baseNode (segment t u x)
  have hd := ((diff_piece a F) (segment t u x)).hasFDerivAt.comp_hasDerivAt x (segment_deriv t u x)
  rw [piece_linear] at hd
  apply hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Ici
  filter_upwards [cell_right ht hu h hx] with r hr
  exact hr.interp_eq F

lemma ray_antitone {y : g.Var → ℝ} (hy : g.Feas y) (k : Bool)
    (ht : Inside t) (hu : Inside u) (h : t ≤ u) :
    AntitoneOn (raySlope (fun v => ev (g.U k v) y) t u) (Icc 0 1) := by
  intro r hr s hs hrs
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (hy.interp_DR k i (segment_in ht hu h hr) (segment_in ht hu h hs) (segment_mono h hrs))
    (sub_nonneg.mpr (h i))

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.ray_right
#print axioms Tight.FiniteLP.Mesh.ray_antitone
