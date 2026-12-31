import GridStepFunction

/-! 横向扰动后的短线段差商，被同一对平移端点同时夹逼。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open Set
variable {g : Mesh} {x z v : g.Space} {η σ t ℓ : ℝ} {y : g.Var → ℝ}

lemma raySlope_single (F : g.Node → ℝ) (x : g.Space) (i : g.Axis) (t r : ℝ) :
    raySlope F x (x+t • stepVec i) r =
      t * partialCell (baseNode (segment x (x+t • stepVec i) r))
        (segment x (x+t • stepVec i) r) F i := by
  unfold raySlope
  simp [stepVec,Pi.single_apply,mul_ite,ite_mul]

lemma Around.nearby (ha : Around x ℓ) (hd : ∀ j, |z j - x j| ≤ ℓ) : Inside z := by
  intro j
  obtain ⟨hl,hu⟩ := ha j
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp (hd j)
  exact ⟨by linarith only [hl,hd₁],(le_div_iff₀' g.mpos).mp
    (show z j ≤ g.wall j by linarith only [hu,hd₂])⟩

lemma narrow_range (x : g.Space) (i : g.Axis) (hv : ∀ j, |v j| < σ/2)
    (ht : 0 ≤ t) (ht' : t ≤ σ/2) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (j : g.Axis) :
    |segment (x-v) (x-v+t • stepVec i) r j - x j| ≤ σ := by
  have h₁ := mul_nonneg ht (stepVec_range i j).1
  have h₂ := mul_le_of_le_one_right ht (stepVec_range i j).2
  have h₃ := mul_nonneg hr.1 h₁
  have h₄ := mul_le_of_le_one_left h₁ hr.2
  obtain ⟨hl,hu⟩ := abs_lt.mp (hv j)
  simp only [segment,add_sub_cancel_left,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  exact abs_le.mpr ⟨by linarith only [ht,ht',hu,h₃],by linarith only [ht',hl,h₂,h₄]⟩

lemma extend_inc (F : g.Node → ℝ) (hx : Inside x) (hz : Inside z) (hxz : x ≤ z)
    {l u : ℝ} (he : ∀ r ∈ Ico (0:ℝ) 1, l ≤ raySlope F x z r ∧ raySlope F x z r ≤ u) :
    l ≤ extend F z - extend F x ∧ extend F z - extend F x ≤ u := by
  have hc : ContinuousOn (fun r => interp F (segment x z r)) (Icc 0 1) :=
    (interp_cont F).comp
      (continuous_iff_continuousAt.mpr (fun s => (segment_deriv x z s).continuousAt)).continuousOn
      (fun _ hr => segment_in hx hz hxz hr)
  have hu := slope_ceiling zero_le_one hc (fun _ hr => ray_right F hx hz hxz hr)
    (fun r hr => (he r hr).2)
  have hl := slope_ceiling (f := fun r => -interp F (segment x z r))
    (d := fun r => -raySlope F x z r) zero_le_one hc.neg
    (fun _ hr => (ray_right F hx hz hxz hr).neg) (fun r hr => neg_le_neg (he r hr).1)
  simp only [extend,hz.clip_eq,hx.clip_eq,segment_one,segment_zero] at hu hl ⊢
  constructor <;> linarith only [hu,hl]

lemma Feas.narrow_inc (hy : g.Feas y) (hw : Widths η σ) (i : g.Axis)
    (hp : Paired x) (ha : Around x (Noise.width g σ))
    (hv : ∀ j, |v j| < σ/2) (ht : 0 ≤ t) (ht' : t ≤ σ/2) :
    let p := indexAt x hp (-Noise.width g σ)
    let n := indexAt x hp (Noise.width g σ)
    let F := extend fun z => ev (g.U false z) y
    t * ev (g.s n i) y ≤ F (x+t • stepVec i-v) - F (x-v) ∧
    F (x+t • stepVec i-v) - F (x-v) ≤ t * ev (g.s p i) y := by
  have he {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) := narrow_range x i hv ht ht' hr
  have hh : σ ≤ Noise.width g σ := by unfold Noise.width; linarith only [g.h_pos]
  have hn (r) (hr : r ∈ Icc (0:ℝ) 1) :=
    ha.nearby (fun j => (he hr j).trans hh)
  have hl : Inside (x-v) := by simpa using hn 0 (left_mem_Icc.mpr zero_le_one)
  have hu : Inside (x-v+t • stepVec i) := by simpa using hn 1 (right_mem_Icc.mpr zero_le_one)
  dsimp only
  rw [add_sub_right_comm]
  apply extend_inc _ hl hu (le_bump _ ht i)
  intro r hr
  rw [raySlope_single]
  have hr' : r ∈ Icc (0:ℝ) 1 := ⟨hr.1,hr.2.le⟩
  have hs := sandwich hp ha hw.hs.le le_rfl (he hr') (hn r hr').cell
  obtain ⟨h₁,h₂⟩ := hs.interval hy (hn r hr').cell i
  exact ⟨mul_le_mul_of_nonneg_left h₁ ht,mul_le_mul_of_nonneg_left h₂ ht⟩

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Feas.narrow_inc
