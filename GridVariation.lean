import GridReal

noncomputable section
open scoped ContDiff
namespace Tight.Lift
open Set
variable {d : ℕ} {F : ℝ → X d → ℝ}

lemma joint_dir (hf : ContDiff ℝ ∞ (fun z : ℝ × X d => F z.1 z.2)) (i : Axis d) :
    ContDiff ℝ ∞ (fun z : ℝ × X d => dir (F z.1) i z.2) := by
  let H := fun z : ℝ × X d => F z.1 z.2
  have he : (fun z : ℝ × X d => dir (F z.1) i z.2) =
      fun z => fderiv ℝ H z (0,unitVec i) := by
    funext z
    have h : ContDiff ℝ ∞ (F z.1) := hf.comp (contDiff_const.prodMk contDiff_id)
    have hd : HasDerivAt (fun t : ℝ => z.2+t • unitVec i) (unitVec i) 0 := by
      simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (unitVec i)).const_add z.2)
    have ha := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_const (0:ℝ) z.1).prodMk hd)
    apply (dir_axis h z.2 i).unique
    simpa only [Function.comp_def,zero_smul,add_zero,H] using ha
  rw [he]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma joint_entry (hf : ContDiff ℝ ∞ (fun z : ℝ × X d => F z.1 z.2)) (i j : Axis d) :
    ContDiff ℝ ∞ (fun z : ℝ × X d => entry (F z.1) z.2 i j) := by
  have h (t : ℝ) : ContDiff ℝ ∞ (F t) := hf.comp (contDiff_const.prodMk contDiff_id)
  simp_rw [← dir_dir (h _)]
  exact joint_dir (F := fun t => dir (F t) j) (joint_dir hf j) i

lemma family_variation {ι : Type} [Fintype ι] {s : Set (X d)} (hs : IsCompact s)
    (G : ι → ℝ × X d → ℝ) (hg : ∀ i, ContDiff ℝ ∞ (G i)) :
    ∃ C, 0 ≤ C ∧ ∀ i (t : ℝ), t ∈ Icc (0:ℝ) 1 →
      ∀ x ∈ s, |G i (t,x) - G i (0,x)| ≤ C*t := by
  let D (i : ι) (z : ℝ × X d) := fderiv ℝ (G i) z (1,0)
  have hc (i : ι) : Continuous (D i) :=
    ((hg i).fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const
  obtain ⟨C,hC,h⟩ := FiniteLP.Mesh.finite_bound
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod hs) D hc
  refine ⟨C,hC,?_⟩
  intro i t ht x hx
  have hd (a : ℝ) : HasDerivAt (fun b : ℝ => G i (b,x)) (D i (a,x)) a :=
    ((hg i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_id' a).prodMk (hasDerivAt_const a x))
  have hb (a : ℝ) (ha : a ∈ Ico (0:ℝ) 1) : ‖D i (a,x)‖ ≤ C := by
    rw [Real.norm_eq_abs]
    exact h i (a,x) ⟨⟨ha.1,ha.2.le⟩,hx⟩
  simpa only [Real.norm_eq_abs,sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment'
    (f' := fun a => D i (a,x)) (fun a _ => (hd a).hasDerivWithinAt) hb t ht

theorem entry_variation (hf : ContDiff ℝ ∞ (fun z : ℝ × X d => F z.1 z.2))
    {s : Set (X d)} (hs : IsCompact s) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ s,
      |F t x - F 0 x| ≤ C*t ∧ ∀ i j, |entry (F t) x i j - entry (F 0) x i j| ≤ C*t := by
  let G : Option (Axis d × Axis d) → ℝ × X d → ℝ
    | none => fun z => F z.1 z.2
    | some (i,j) => fun z => entry (F z.1) z.2 i j
  have hg (k) : ContDiff ℝ ∞ (G k) := by
    rcases k with _|⟨i,j⟩
    · exact hf
    exact joint_entry hf i j
  obtain ⟨C,hC,h⟩ := family_variation hs G hg
  exact ⟨C,hC,fun t ht x hx => ⟨h none t ht x hx, fun i j => h (some (i,j)) t ht x hx⟩⟩

end Tight.Lift
#print axioms Tight.Lift.entry_variation
