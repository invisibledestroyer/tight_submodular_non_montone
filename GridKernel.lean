import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! 实际的光滑紧支撑概率核及卷积。用平方和定义，适用于任意有限坐标集。 -/
noncomputable section
namespace Tight.Kernel
open MeasureTheory Set
open scoped ContDiff Convolution

variable {ι : Type} [Fintype ι]
abbrev Vec (ι : Type) := ι → ℝ

def raw (c : Vec ι) (r : ℝ) (x : Vec ι) :=
  expNegInvGlue (r^2 - ∑ i, (x i - c i)^2)

lemma raw_nn (c : Vec ι) (r : ℝ) : 0 ≤ raw c r := fun _ => expNegInvGlue.nonneg _

lemma raw_smooth (c : Vec ι) (r : ℝ) : ContDiff ℝ ∞ (raw c r) := by
  apply expNegInvGlue.contDiff.comp
  apply contDiff_const.sub
  apply ContDiff.sum
  intro i _
  exact ((contDiff_apply ℝ ℝ i).sub contDiff_const).pow 2

lemma raw_dist {c x : Vec ι} {r : ℝ} (hr : 0 < r) (h : raw c r x ≠ 0) (i : ι) :
    |x i - c i| < r := by
  have he : 0 < r^2 - ∑ j, (x j - c j)^2 := lt_of_not_ge fun ha =>
    h (expNegInvGlue.zero_of_nonpos ha)
  have hs := Finset.single_le_sum (f := fun j => (x j - c j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← sq_lt_sq₀ (abs_nonneg _) hr.le, sq_abs]
  exact hs.trans_lt (sub_pos.mp he)

lemma raw_compact (c : Vec ι) {r : ℝ} (hr : 0 < r) : HasCompactSupport (raw c r) := by
  refine exists_compact_iff_hasCompactSupport.mp
    ⟨Icc (fun i => c i - r) (fun i => c i + r), isCompact_Icc, ?_⟩
  intro x hx
  by_contra h
  exact hx ⟨fun i => by linarith only [(abs_lt.mp (raw_dist hr h i)).1],
    fun i => by linarith only [(abs_lt.mp (raw_dist hr h i)).2]⟩



def mass (c : Vec ι) (r : ℝ) := ∫ x, raw c r x

lemma mass_pos (c : Vec ι) {r : ℝ} (hr : 0 < r) : 0 < mass c r := by
  have hp : 0 < raw c r c := by
    apply expNegInvGlue.pos_of_pos
    simpa using pow_pos hr 2
  exact (raw_smooth c r).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (raw_compact c hr) (raw_nn c r) hp.ne'

def density (c : Vec ι) (r : ℝ) (x : Vec ι) := raw c r x / mass c r

lemma smooth (c : Vec ι) (r : ℝ) : ContDiff ℝ ∞ (density c r) :=
  (raw_smooth c r).div_const _

lemma nn (c : Vec ι) {r : ℝ} (hr : 0 < r) (x : Vec ι) : 0 ≤ density c r x :=
  div_nonneg (raw_nn c r x) (mass_pos c hr).le

lemma dist {c x : Vec ι} {r : ℝ} (hr : 0 < r) (h : density c r x ≠ 0) (i : ι) :
    |x i - c i| < r :=
  raw_dist hr (fun he => h (by rw [density,he,zero_div])) i

lemma compact (c : Vec ι) {r : ℝ} (hr : 0 < r) : HasCompactSupport (density c r) := by
  unfold density
  simp only [div_eq_mul_inv]
  exact (raw_compact c hr).mul_right

lemma normalized (c : Vec ι) {r : ℝ} (hr : 0 < r) : (∫ x, density c r x) = 1 := by
  simp only [density,div_eq_mul_inv,integral_mul_const]
  exact mul_inv_cancel₀ (mass_pos c hr).ne'

def mean (c : Vec ι) (r : ℝ) (F : Vec ι → ℝ) := ∫ x, density c r x * F x

lemma mean_const (c : Vec ι) {r : ℝ} (hr : 0 < r) (b : ℝ) :
    mean c r (fun _ => b) = b := by
  rw [mean,integral_mul_const,normalized c hr,one_mul]

lemma weighted {F : Vec ι → ℝ} (c : Vec ι) {r : ℝ} (hr : 0 < r) (hf : Continuous F) :
    Integrable (fun x => density c r x * F x) :=
  ((smooth c r).continuous.mul hf).integrable_of_hasCompactSupport
    (compact c hr).mul_right

lemma mean_le {F G : Vec ι → ℝ} {c : Vec ι} {r : ℝ} (hr : 0 < r) (hf : Continuous F)
    (hg : Continuous G) (h : ∀ x, (∀ i, |x i - c i| < r) → F x ≤ G x) :
    mean c r F ≤ mean c r G := by
  apply integral_mono (weighted c hr hf) (weighted c hr hg)
  intro x
  by_cases e : density c r x = 0
  · simp [e]
  exact mul_le_mul_of_nonneg_left (h x (dist hr e)) (nn _ hr _)

local instance negReal : (volume : Measure ℝ).IsNegInvariant := by
  constructor
  change Measure.map (fun x : ℝ => -x) volume = volume
  simpa using Real.smul_map_volume_mul_left (show (-1:ℝ) ≠ 0 by norm_num)

lemma average_smooth {F : Vec ι → ℝ} (c : Vec ι) {r : ℝ} (hr : 0 < r) (hf : Continuous F) :
    ContDiff ℝ ∞ (fun x => mean c r (fun y => F (x-y))) := by
  exact (compact c hr).contDiff_convolution_left (L := ContinuousLinearMap.mul ℝ ℝ)
    (smooth c r) (hf.locallyIntegrable (μ := volume))


lemma mean_smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → Vec ι → ℝ} (c : Vec ι) {r : ℝ} (hr : 0 < r)
    (hf : ContDiff ℝ ∞ (fun p : P × Vec ι => F p.1 p.2)) :
    ContDiff ℝ ∞ (fun p => mean c r (F p)) := by
  let G := fun (p : P) (x : Vec ι) => density c r x * F p x
  obtain ⟨k,hk,he⟩ := exists_compact_iff_hasCompactSupport.mpr (compact c hr)
  have hc : ContDiff ℝ ∞ (fun q : P × Vec ι => G q.1 q.2) :=
    ((smooth c r).comp contDiff_snd).mul hf
  have hp := contDiffOn_convolution_left_with_param_comp (μ := volume)
    (ContinuousLinearMap.mul ℝ ℝ) (v := fun _ : P => (0 : Vec ι))
    (f := fun _ => (1:ℝ)) (g := G) (n := ⊤) contDiffOn_const isOpen_univ hk
    (fun p x _ hx => by simp [G,he x hx]) (continuous_const.locallyIntegrable) hc.contDiffOn
  rw [← contDiffOn_univ]
  simpa [convolution,G,mean] using hp

end Tight.Kernel
#print axioms Tight.Kernel.normalized
#print axioms Tight.Kernel.mean_le
#print axioms Tight.Kernel.average_smooth
#print axioms Tight.Kernel.mean_smooth
