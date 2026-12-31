import GridRay

/-! 实数线段的右导数比较以及两张插值表的射线凹性。 -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open Set

lemma slope_ceiling {f d : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ r ∈ Ico a b, HasDerivWithinAt f (d r) (Ici r) r)
    (he : ∀ r ∈ Ico a b, d r ≤ K) : f b ≤ f a + (b-a) * K := by
  let B := fun r => f a + (r-a)*K
  have hB (r) : HasDerivAt B K r := by
    simpa [B] using ((((hasDerivAt_id' r).sub_const a).mul_const K).const_add (f a))
  exact image_le_of_deriv_right_le_deriv_boundary (B := B) (B' := fun _ => K) hc hd
    (by simp [B]) (continuous_iff_continuousAt.mpr (fun r => (hB r).continuousAt)).continuousOn
    (fun r _ => (hB r).hasDerivWithinAt) he (right_mem_Icc.mpr hab)

lemma right_chord {f d : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ r ∈ Ico (0:ℝ) 1, HasDerivWithinAt f (d r) (Ici r) r)
    (he : AntitoneOn d (Icc 0 1)) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    (1-r)*f 0 + r*f 1 ≤ f r := by
  have h₁ : -f r ≤ -f 0 + (r-0) * (-d r) := by
    refine slope_ceiling (f := fun x => -f x) (d := fun x => -d x) hr.1
      (hc.neg.mono (Icc_subset_Icc le_rfl hr.2)) ?_ ?_
    · intro x hx
      exact (hd x ⟨hx.1,hx.2.trans_le hr.2⟩).neg
    intro x hx
    exact neg_le_neg (he ⟨hx.1,hx.2.le.trans hr.2⟩ hr hx.2.le)
  have h₂ : f 1 ≤ f r + (1-r)*d r := by
    refine slope_ceiling (d := d) hr.2 (hc.mono (Icc_subset_Icc hr.1 le_rfl)) ?_ ?_
    · intro x hx
      exact hd x ⟨hr.1.trans hx.1,hx.2⟩
    intro x hx
    exact he hr ⟨hr.1.trans hx.1,hx.2.le⟩ hx.1
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hr.2),mul_le_mul_of_nonneg_left h₂ hr.1]

variable {g : Mesh} {t u : g.Space} {y : g.Var → ℝ}

def table (y : g.Var → ℝ) (k : Bool) : g.Space → ℝ :=
  interp (fun v => ev (g.U k v) y)

lemma Feas.chord (hy : g.Feas y) (k : Bool) (ht : Inside t) (hu : Inside u)
    (h : t ≤ u) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    (1-r)*table y k t + r*table y k u ≤ table y k (segment t u r) := by
  have hc : ContinuousOn (fun x => table y k (segment t u x)) (Icc 0 1) :=
    (interp_cont _).comp
      (continuous_iff_continuousAt.mpr (fun s => (segment_deriv t u s).continuousAt)).continuousOn
      (fun _ hx => segment_in ht hu h hx)
  simpa only [segment_zero,segment_one] using right_chord hc
    (fun _ hx => ray_right _ ht hu h hx) (ray_antitone hy k ht hu h) hr

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Feas.chord
