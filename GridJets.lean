import GridTransverse

/-! 平均的每一次切向求导只改变共享平移核及外层标量。 -/
noncomputable section
open scoped ContDiff
namespace Tight.Kernel.Test
variable {ι : Type} [Fintype ι] {K F : Vec ι → ℝ}

lemma corr_at (hk : Test K) (hf : Continuous F) (v b : Vec ι) (a t : ℝ) :
    HasDerivAt (fun s => corr K F (v+(a*s) • b))
      (a * corr (D K b) F (v+(a*t) • b)) t := by
  have he := hk.corr_deriv hf (v+(a*t) • b) b a
  have hd := (hasDerivAt_id' t).sub_const t
  have h₀ : HasDerivAt (fun r => corr K F (v+(a*t) • b+(a*r) • b))
      (a * corr (D K b) F (v+(a*t) • b)) (t-t) := by rwa [sub_self]
  have h := h₀.comp (h := fun s : ℝ => s-t) t hd
  have eq (s : ℝ) : v+(a*t) • b+(a*(s-t)) • b = v+(a*s) • b := by
    rw [add_assoc,← add_smul,show a*t+a*(s-t) = a*s by ring]
  simpa only [Function.comp_def,eq,mul_one] using h

end Tight.Kernel.Test

namespace Tight.FiniteLP.Mesh
variable {g : Mesh} {η : ℝ} {F K : g.Shared → ℝ} {a : Stretch → ℝ}

def dp (i : g.Param) (f : g.Shared → ℝ) (w : g.Shared) := fderiv ℝ f w (paramVec i)

lemma dp_has (hf : ContDiff ℝ ∞ F) (w : g.Shared) (i : g.Param) :
    HasDerivAt (fun t : ℝ => F (w+t • paramVec i)) (dp i F w) 0 := by
  have hd : HasDerivAt (fun t : ℝ => w+t • paramVec i) (paramVec i) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (paramVec i)).const_add w)
  have h := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  simpa only [Function.comp_def,zero_smul,add_zero,dp] using h

lemma dp_averaged (he : 0 < η) (hf : Continuous F) (hk : Kernel.Test K)
    (ha : ContDiff ℝ ∞ a) (i : g.Param) :
    dp i (averaged η a K F) =
      averaged η (fun θ => a θ * rate η i θ) (Kernel.D K (paramVec i)) F := by
  funext w
  let v := fun t : ℝ => w + t • paramVec i
  let U := fun t θ => centerOf η (dup (v t)) θ
  have hc : Continuous (fun p : ℝ × Stretch => U p.1 p.2) :=
    (center_smooth g η).continuous.comp
      ((continuous_const.add (continuous_fst.smul continuous_const)).prodMk continuous_snd)
  let G := fun t θ => a θ * Kernel.corr K F (U t θ)
  let G' := fun t θ => (a θ * rate η i θ) * Kernel.corr (Kernel.D K (paramVec i)) F (U t θ)
  have h₁ : Continuous (fun p : ℝ × Stretch => G p.1 p.2) :=
    (ha.continuous.comp continuous_snd).mul ((hk.corr_smooth hf).continuous.comp hc)
  have h₂ : Continuous (fun p : ℝ × Stretch => G' p.1 p.2) :=
    ((ha.continuous.mul (rate_smooth η i).continuous).comp continuous_snd).mul
      (((hk.next _).corr_smooth hf).continuous.comp hc)
  have hd (t : ℝ) (θ : Stretch) : HasDerivAt (fun r => G r θ) (G' t θ) t := by
    simp only [G,G',U,v,center_axis,mul_assoc]
    exact (hk.corr_at hf _ _ _ _).const_mul _
  have hi := Kernel.mean_deriv (middle η) (half_pos he) h₁ h₂ hd 0
  apply (dp_has (averaged_smooth he hf hk ha) w i).unique
  simpa only [G,G',U,v,zero_smul,add_zero] using hi

def djet : List g.Param → (g.Shared → ℝ) → g.Shared → ℝ
  | [], f => f
  | i::l, f => dp i (djet l f)

def differentiated : List g.Param → (g.Shared → ℝ) → g.Shared → ℝ
  | [], K => K
  | i::l, K => Kernel.D (differentiated l K) (paramVec i)

def coeff (η : ℝ) : List g.Param → Stretch → ℝ
  | [], _ => 1-2*η
  | i::l, θ => coeff η l θ * rate η i θ

lemma coeff_smooth (η : ℝ) (l : List g.Param) : ContDiff ℝ ∞ (coeff η l) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih => exact ih.mul (rate_smooth η i)

lemma differentiated_test (hk : Kernel.Test K) (l : List g.Param) :
    Kernel.Test (differentiated l K) := by
  induction l with
  | nil => exact hk
  | cons i l ih => exact ih.next _

lemma djet_formula {y : g.Var → ℝ} {σ : ℝ} (h : Widths η σ)
    (j : Fin g.d) (l : List g.Param) :
    djet l (denseError η σ y j) =
      averaged η (coeff η l) (differentiated l (g.central η)) (transverse σ y j) := by
  have hk : Kernel.Test (g.central η) :=
    ⟨Kernel.smooth _ _,Kernel.compact _ (by linarith only [h.he])⟩
  induction l with
  | nil => exact h.dense_eq y j
  | cons i l ih =>
    rw [djet,ih,dp_averaged h.he (transverse_smooth h.hs y j).continuous
      (differentiated_test hk l) (coeff_smooth η l)]
    rfl

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.dp_averaged
#print axioms Tight.FiniteLP.Mesh.djet_formula
