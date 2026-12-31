import LiftScore

noncomputable section
namespace Tight.Lift
open Repair Certificate Balance Set
open scoped ContDiff
variable {d : ℕ} {p : ListQ d} {F : X d → ℝ}

def factor (p : ListQ d) (i : Index d) :=
  if i = 0 then (1 - rates p i) / rates p i else 1

def scaleBox (p : ListQ d) : E (Index d) →L[ℝ] X d :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x i => (x.1 i, factor p i * x.2 i)
    map_add' := by intros; ext <;> simp [mul_add]
    map_smul' := by intros; ext <;> simp; ring }

def param (p : ListQ d) (w : W d) : W d := fun i =>
  if i = 0 then w i / rates p i else w i

lemma factor_pos (hp : valid p) (i : Index d) : 0 < factor p i := by
  unfold factor
  split
  · exact div_pos (sub_pos.mpr (hp i).2) (hp i).1
  · exact zero_lt_one

lemma scale_mem (hp : valid p) {x : E (Index d)} (hx : x ∈ cube (Index d)) :
    box p (scaleBox p x) := by
  intro i
  have h := (factor_pos hp i).le
  exact ⟨hx.1.1 i,hx.2.1 i,mul_nonneg h (hx.1.2 i),
    mul_le_of_le_one_right h (show x.2 i ≤ 1 from hx.2.2 i)⟩

lemma scale_witness (p : ListQ d) : scaleBox p (1,0) = witness d := by
  funext i
  change ((1 : W d) i, factor p i * (0 : W d) i) = (1,0)
  simp

lemma scale_diag (hp : valid p) (w : W d) :
    scaleBox p (w,w) = T p (param p w) := by
  funext i
  change (w i,factor p i * w i) = _
  by_cases h : i = 0
  · have hq := (hp i).1.ne'
    simp only [T,Balance.diagonal,sparse,decide_eq_true_eq, factor,param, if_pos h]
    ext <;> field_simp
  · simp [T,Balance.diagonal,sparse,factor,param,h]

lemma full_param (hp : valid p) {w : W d} (hw : w ∈ Icc (0 : W d) 1) :
    full p (param p w) := by
  intro i
  have h := (hp i).1
  unfold param
  split
  · exact ⟨div_nonneg (hw.1 i) h.le, div_le_div_of_nonneg_right (hw.2 i) h.le⟩
  · exact ⟨hw.1 i,hw.2 i⟩

lemma feasible_param (hp : valid p) {w : W d} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ (p i : ℝ)) :
    feasible p (param p w) := by
  intro i
  have h := (hp i).1
  unfold param
  split
  · exact ⟨div_nonneg (hw i).1 h.le, (div_le_one h).mpr (hw i).2⟩
  · exact hw i

def which : A (Index d) → Axis d := Sum.elim (fun i => (i,true)) (fun i => (i,false))
def amp (p : ListQ d) : A (Index d) → ℝ := Sum.elim (fun _ => 1) (factor p)

lemma scale_axis (p : ListQ d) (i : A (Index d)) :
    scaleBox p (axis i) = amp p i • unitVec (which i) := by
  funext j
  change ((axis i).1 j, factor p j * (axis i).2 j) = _
  cases i with
  | inl k => by_cases h : j = k <;> simp [axis,amp,unitVec,which,h]
  | inr k => by_cases h : j = k <;> simp [axis,amp,unitVec,which,h]

def pull (p : ListQ d) (F : X d → ℝ) (x : E (Index d)) := F (scaleBox p x)

lemma smooth_pull (p : ListQ d) (hf : ContDiff ℝ ∞ F) : Smooth (pull p F) :=
  hf.comp (scaleBox p).contDiff

lemma dpull (p : ListQ d) (hf : ContDiff ℝ ∞ F) (v : E (Index d)) :
    D v (pull p F) = pull p (fun y => fderiv ℝ F y (scaleBox p v)) := by
  funext x
  have h := fderiv_comp x (hf.differentiable (by simp) (scaleBox p x))
    ((scaleBox p).differentiable x)
  rw [(scaleBox p).fderiv] at h
  exact DFunLike.congr_fun h v

lemma dr_pull (hp : valid p) (hf : ContDiff ℝ ∞ F)
    (hd : ∀ x, box p x → ∀ i j, entry F x i j ≤ 0) : DR2 (pull p F) := by
  have ha (i : A (Index d)) : 0 ≤ amp p i := by
    cases i with
    | inl k => exact zero_le_one
    | inr k => exact (factor_pos hp k).le
  intro x hx i j
  have hs := hf.fderiv_right (m := ∞) (by simp)
  have hsm : ContDiff ℝ ∞ (fun y => fderiv ℝ F y (scaleBox p (axis i))) :=
    hs.clm_apply contDiff_const
  rw [dpull p hf,dpull p hsm]
  simp only [pull]
  rw [fderiv_clm_apply (hs.differentiable (by simp) (scaleBox p x)) (differentiableAt_const (scaleBox p (axis i)))]
  simp [scale_axis]
  exact mul_nonpos_of_nonneg_of_nonpos (ha j)
    (mul_nonpos_of_nonneg_of_nonpos (ha i) (hd _ (scale_mem hp hx) (which j) (which i)))

lemma scale_line (hp : valid p) (w : W d) (i : Index d) (t : ℝ) :
    scaleBox p ((w,w) + t • normal p i) =
      line sparse (rates p) (param p w) i ((if i = 0 then 1 - rates p i else 1) * t) := by
  rw [map_add, scale_diag hp, map_smul]
  funext j
  have he : scaleBox p (normal p i) j =
      ((normal p i).1 j, factor p j * (normal p i).2 j) := rfl
  simp only [Pi.add_apply, Pi.smul_apply, he]
  by_cases h : j = i
  · subst j
    by_cases hi : i = 0
    · subst i
      have hq : (p 0:ℝ) ≠ 0 := (hp 0).1.ne'
      ext <;> simp [T,Balance.diagonal,line,sparse,normal,axis,factor,rates] <;> field_simp <;> ring
    · ext <;> simp [T,Balance.diagonal,line,sparse,normal,axis,factor,hi,rates] <;> ring
  · simp [T,Balance.diagonal,line,normal,axis,h]


lemma bal_pull (hp : valid p) (hf : ContDiff ℝ ∞ F)
    (hb : ∀ w, full p w → ∀ i,
      HasDerivAt (fun t => F (line sparse (rates p) w i t)) 0 0) : Bal p (pull p F) := by
  intro i w hw
  let c := if i = 0 then 1 - rates p i else 1
  have h := along (smooth_pull p hf) (w,w) (normal p i) 0
  rw [zero_smul,add_zero] at h
  apply h.unique
  unfold pull
  simp_rw [scale_line hp]
  have h₁ : HasDerivAt (fun t => F (line sparse (rates p) (param p w) i t)) 0 (c*0) := by
    rw [mul_zero]; exact hb _ (full_param hp hw) i
  simpa [Function.comp_def,c] using h₁.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_mul c)

#print axioms dr_pull
#print axioms bal_pull
end Tight.Lift
