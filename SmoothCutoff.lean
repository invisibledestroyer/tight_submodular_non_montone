import SmoothHinge

noncomputable section
namespace Tight.Saturation
open Real Set Filter Topology
open scoped ContDiff

def ψ (B b : ℝ) := b - B * hinge (b/B - 1)
def P (B b : ℝ) := 1 - smoothTransition (b/B - 1)
def Q (B b : ℝ) := -deriv smoothTransition (b/B - 1) / B
def R (B b : ℝ) := -deriv (deriv smoothTransition) (b/B - 1) / B^2

variable {B b : ℝ}
@[fun_prop] lemma ψ_smooth (B) : ContDiff ℝ ∞ (ψ B) := by
  unfold ψ
  fun_prop

@[fun_prop] lemma P_smooth (B) : ContDiff ℝ ∞ (P B) := by
  unfold P
  fun_prop

lemma ψ_deriv (hB : 0 < B) (b) : HasDerivAt (ψ B) (P B b) b := by
  have hd := ((hasDerivAt_id' b).div_const B).sub_const 1
  have h := (hasDerivAt_id' b).sub (((hinge_deriv _).comp b hd).const_mul B)
  convert h using 1
  unfold P
  field_simp

lemma trans_smooth : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
lemma trans'_smooth : ContDiff ℝ ∞ (deriv smoothTransition) :=
  (contDiff_infty_iff_deriv.mp trans_smooth).2

lemma P_deriv (B b) : HasDerivAt (P B) (Q B b) b := by
  have hd := ((hasDerivAt_id' b).div_const B).sub_const 1
  have h := (((trans_smooth.differentiable (by simp) _).hasDerivAt).comp b hd).const_sub 1
  convert h using 1
  unfold Q
  ring

lemma Q_deriv (B b) : HasDerivAt (Q B) (R B b) b := by
  have hd := ((hasDerivAt_id' b).div_const B).sub_const 1
  have h := (((trans'_smooth.differentiable (by simp) _).hasDerivAt).comp b hd).neg.div_const B
  convert h using 1
  unfold R
  ring

lemma P_range (B b) : 0 ≤ P B b ∧ P B b ≤ 1 :=
  ⟨sub_nonneg.mpr (smoothTransition.le_one _),sub_le_self _ (smoothTransition.nonneg _)⟩

lemma Q_sign (hB : 0 < B) (b) : Q B b ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr smoothTransition.monotone.deriv_nonneg) hB.le

lemma ψ_mono (hB : 0 < B) : Monotone (ψ B) :=
  monotone_of_deriv_nonneg (fun b => (ψ_deriv hB b).differentiableAt)
    (fun b => (ψ_deriv hB b).deriv.symm ▸ (P_range B b).1)

lemma before (hB : 0 < B) (hb : b ≤ B) : ψ B b = b ∧ P B b = 1 := by
  have h : b/B - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hB).mpr hb)
  simp [ψ,P,hinge_zero h,smoothTransition.zero_of_nonpos h]

lemma after (hB : 0 < B) (hb : 2*B ≤ b) : ψ B b = 3*B/2 ∧ P B b = 0 := by
  have h : 1 ≤ b/B - 1 := by linarith only [(le_div_iff₀ hB).mpr hb]
  unfold ψ P
  rw [hinge_linear h,smoothTransition.one_of_one_le h,sub_self]
  refine ⟨?_,rfl⟩
  field_simp
  ring

lemma ψ_le (hB : 0 < B) (b) : ψ B b ≤ b := sub_le_self _ (mul_nonneg hB.le (hinge_nn _))

lemma ψ_range (hB : 0 < B) (hb : 0 ≤ b) : 0 ≤ ψ B b ∧ ψ B b ≤ 2*B := by
  refine ⟨(before hB hB.le).1.ge.trans (ψ_mono hB hb),?_⟩
  rcases le_total b (2*B) with hl|hl
  · exact (ψ_le hB b).trans hl
  rw [(after hB hl).1]
  linarith

lemma ψ_ge (hB : 0 < B) (hb : B ≤ b) : B ≤ ψ B b :=
  (before hB le_rfl).1.ge.trans (ψ_mono hB hb)

lemma off (hB : 0 < B) (hb : b ∉ Icc B (2*B)) : Q B b = 0 ∧ R B b = 0 := by
  have hh : ∀ᶠ t in 𝓝 b, P B t = P B b := by
    rw [mem_Icc,not_and_or,not_le,not_le] at hb
    rcases hb with h|h
    · filter_upwards [gt_mem_nhds h] with t ht
      rw [(before hB ht.le).2,(before hB h.le).2]
    filter_upwards [lt_mem_nhds h] with t ht
    rw [(after hB ht.le).2,(after hB h.le).2]
  have hq : Q B =ᶠ[𝓝 b] fun _ => 0 := by
    filter_upwards [eventually_eventually_nhds.mpr hh] with t ht
    have ht' : P B =ᶠ[𝓝 t] fun _ => P B b := ht
    rw [← (P_deriv B t).deriv,ht'.deriv_eq,deriv_const']
  refine ⟨hq.eq_of_nhds,?_⟩
  rw [← (Q_deriv B b).deriv,hq.deriv_eq,deriv_const']

structure Bounds (M₂ M₃ : ℝ) : Prop where
  nn : 0 ≤ M₂ ∧ 0 ≤ M₃
  q : ∀ B, 0 < B → ∀ b, |Q B b| ≤ M₂ * (1/B)
  r : ∀ B, 0 < B → ∀ b, |R B b| ≤ M₃ * (1/B)^2

theorem exists_bounds : ∃ M₂ M₃ : ℝ, Bounds M₂ M₃ := by
  have hn : (Icc (0:ℝ) 1).Nonempty := ⟨0,le_rfl,zero_le_one⟩
  have hc := (contDiff_infty_iff_deriv.mp trans'_smooth).2.continuous
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn hn trans'_smooth.continuous.abs.continuousOn
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMaxOn hn hc.abs.continuousOn
  have hf (B : ℝ) (hp : 0 < B) (t : ℝ) (ht : t ∈ Icc B (2*B)) :
      t/B-1 ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact sub_nonneg.mpr ((one_le_div hp).mpr ht.1)
    linarith only [(div_le_iff₀ hp).mpr ht.2]
  refine ⟨|deriv smoothTransition x|,|deriv (deriv smoothTransition) y|,
    ⟨abs_nonneg _,abs_nonneg _⟩,?_,?_⟩
  · intro B hp t
    by_cases h : t ∈ Icc B (2*B)
    · rw [Q,abs_div,abs_neg,abs_of_pos hp,← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (hx (hf B hp t h)) hp.le
    rw [(off hp h).1,abs_zero]
    positivity
  · intro B hp t
    by_cases h : t ∈ Icc B (2*B)
    · rw [R,abs_div,abs_neg,abs_of_pos (pow_pos hp _),div_pow,one_pow,← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (hy (hf B hp t h)) (sq_nonneg _)
    rw [(off hp h).2,abs_zero]
    positivity

end Tight.Saturation
#print axioms Tight.Saturation.exists_bounds
#print axioms Tight.Saturation.ψ_range
#print axioms Tight.Saturation.Q_deriv
