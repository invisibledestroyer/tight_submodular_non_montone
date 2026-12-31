import KernelDiff
import KernelJump

/-! 对平移平均求导时，把导数放在固定的光滑权函数上。 -/
noncomputable section
namespace Tight.Kernel
open MeasureTheory Set Filter
open scoped ContDiff
attribute [local instance] negReal

variable {ι : Type} [Fintype ι] {K F : Vec ι → ℝ}

def corr (K F : Vec ι → ℝ) (v : Vec ι) : ℝ := ∫ u, K u * F (v+u)
def D (K : Vec ι → ℝ) (b : Vec ι) (u : Vec ι) : ℝ := -(fderiv ℝ K u b)

structure Test (K : Vec ι → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ K
  compact : HasCompactSupport K

namespace Test
variable (h : Test K)
include h

lemma reg : Regular K := regular h.compact h.smooth

lemma next (b : Vec ι) : Test (D K b) := by
  constructor
  · exact ((h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).neg
  exact (h.compact.fderiv_apply ℝ b).neg

lemma corr_smooth (hf : Continuous F) : ContDiff ℝ ∞ (corr K F) := by
  have h' : Continuous (fun u => F (-u)) := hf.comp continuous_neg
  have hh := h.compact.contDiff_convolution_left (L := ContinuousLinearMap.mul ℝ ℝ)
    h.smooth (h'.locallyIntegrable (μ := volume))
  have hs := hh.comp (contDiff_id.neg : ContDiff ℝ ∞ (fun v : Vec ι => -v))
  have e (x u : Vec ι) : -(-x-u) = x+u := by rw [neg_sub,sub_neg_eq_add,add_comm]
  simpa only [Function.comp_def,convolution,ContinuousLinearMap.mul_apply',
    id_eq,e] using hs

lemma corr_deriv (hf : Continuous F) (v b : Vec ι) (a : ℝ) :
    HasDerivAt (fun t : ℝ => corr K F (v + (a*t) • b)) (a * corr (D K b) F v) 0 := by
  let P := fun (t : ℝ) (u : Vec ι) => u - (a*t) • b
  let G := fun (t : ℝ) (u : Vec ι) => K (P t u) * F (v+u)
  let G' := fun (t : ℝ) (u : Vec ι) => (a * D K b (P t u)) * F (v+u)
  have hP : Continuous (fun p : ℝ × Vec ι => P p.1 p.2) :=
    continuous_snd.sub ((continuous_const.mul continuous_fst).smul continuous_const)
  have hF : Continuous (fun p : ℝ × Vec ι => F (v+p.2)) :=
    hf.comp (continuous_const.add continuous_snd)
  have hg : Continuous (fun p : ℝ × Vec ι => G p.1 p.2) :=
    (h.smooth.continuous.comp hP).mul hF
  have hg' : Continuous (fun p : ℝ × Vec ι => G' p.1 p.2) :=
    (continuous_const.mul ((h.next b).smooth.continuous.comp hP)).mul hF
  have hd (t : ℝ) (u) : HasDerivAt (fun s => G s u) (G' t u) t := by
    have hp : HasDerivAt (fun s => P s u) (-(a • b)) t := by
      simpa only [mul_one] using
        ((((hasDerivAt_id' t).const_mul a).smul_const b).const_sub u)
    have hk := (h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hp
    simpa only [G,G',D,Function.comp_def,map_neg,map_smul,smul_eq_mul,mul_neg] using
      hk.mul_const (F (v+u))
  let I := Icc ((0:ℝ)-1) (0+1)
  let S := (fun p : ℝ × Vec ι => p.2 + (a*p.1) • b) '' (I ×ˢ tsupport K)
  have hs : IsCompact S :=
    (isCompact_Icc.prod h.compact).image
      (continuous_snd.add ((continuous_const.mul continuous_fst).smul continuous_const))
  have hz (t) (ht : t ∈ I) (u) (hu : u ∉ S) : G t u = 0 ∧ G' t u = 0 := by
    have hn : P t u ∉ tsupport K := fun hn => hu ⟨(t,P t u),⟨ht,hn⟩,sub_add_cancel _ _⟩
    simp [G,G',D,image_eq_zero_of_notMem_tsupport hn,fderiv_of_notMem_tsupport ℝ hn]
  have hi := integral_deriv (F := G) (D := G') hg hg' hd hs 0 hz
  have e (t : ℝ) : corr K F (v + (a*t) • b) = ∫ u, G t u := by
    simpa [G,P,corr,add_assoc,add_comm,add_left_comm] using
      (integral_add_right_eq_self (μ := volume) (G t) ((a*t) • b))
  simp_rw [e]
  convert hi using 1
  simp only [corr,G',P,mul_zero,zero_smul,sub_zero,mul_assoc,integral_const_mul]

end Test
end Tight.Kernel

#print axioms Tight.Kernel.Test.next
#print axioms Tight.Kernel.Test.corr_deriv
