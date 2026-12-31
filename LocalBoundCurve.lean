import LocalBoundPayoff
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The sparse slope and both directions of monotonicity of the difference.
    All expectations are finite sums over actual color bits. -/
noncomputable section
namespace Tight.LocalBound
open Finset Compare Sampling
variable {I C Ω : Type} [DecidableEq I] [DecidableEq C] [Fintype C]
   {l : List C} {η q M a b : ℝ} {g : Finset C → ℝ}

def curve (l : List C) (η q M : ℝ) (g : Finset C → ℝ) (b : ℝ) :=
  draw l (fun _ => (η+q*b)/M) g

def excess (l : List C) (η q M : ℝ) (G H : Finset C → ℝ) (b : ℝ) :=
  q * (curve l η q M H b - curve l η q M G b)

omit [Fintype C] in
lemma excess_eq (G H : Finset C → ℝ) :
    excess l η q M G H b =
    (1-q)*curve l η q M G b + q*curve l η q M H b - curve l η q M G b := by
  unfold excess
  ring

lemma curve_diff (hl : Full l) (g : Finset C → ℝ) (η q M : ℝ) :
    Differentiable ℝ (curve l η q M g) :=
  fun b => (draw_slope hl g η q M b).differentiableAt

theorem curve_sandwich (hl : Full l) (hg : Submodular g)
    (hq : 0 ≤ q) (hM : 0 ≤ M) (hab : a ≤ b)
    (ha : 0 ≤ (η+q*a)/M) (hb : (η+q*b)/M ≤ 1) :
    (b-a) * deriv (curve l η q M g) b ≤ curve l η q M g b - curve l η q M g a ∧
    curve l η q M g b - curve l η q M g a ≤ (b-a) * deriv (curve l η q M g) a := by
  have hle : (η+q*a)/M ≤ (η+q*b)/M :=
    div_le_div_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left hab hq) _) hM
  have h := draw_tangent hl hg (x := fun _ => (η+q*a)/M) (y := fun _ => (η+q*b)/M)
    (fun _ => ⟨ha,hle.trans hb⟩) (fun _ => ⟨ha.trans hle,hb⟩) (fun _ => hle)
  have eq : (η+q*b)/M - (η+q*a)/M = (b-a)*(q/M) := by ring
  simp only [eq,← mul_sum,mul_assoc] at h
  unfold curve
  rw [(draw_slope hl _ _ _ _ _).deriv,(draw_slope hl _ _ _ _ _).deriv]
  exact h

theorem curve_DR (hl : Full l) (hg : Submodular g)
    (hq : 0 ≤ q) (hM : 0 ≤ M) {d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    (ha : 0 ≤ (η+q*a)/M) (hb : (η+q*(b+d))/M ≤ 1) :
    curve l η q M g (b+d) - curve l η q M g b ≤
    curve l η q M g (a+d) - curve l η q M g a := by
  have hm : Monotone (fun t : ℝ => (η+q*t)/M) :=
    fun _ _ h => div_le_div_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left h hq) _) hM
  have hp (t : ℝ) (h : a ≤ t) (h' : t ≤ b+d) :
      ProbVec (fun _ : C => (η+q*t)/M) := fun _ => ⟨ha.trans (hm h),(hm h').trans hb⟩
  exact draw_DR hl hg (hp a le_rfl (by linarith)) (hp (a+d) (by linarith) (by linarith))
    (hp b hab (by linarith)) (hp (b+d) (by linarith) le_rfl)
    (fun _ => hm (by linarith : a ≤ a+d)) (fun _ => hm hab)
    (fun _ => hm (by linarith : a+d ≤ b+d)) (fun _ => by ring)

theorem excess_deriv_le (hl : Full l) (G H : Finset C → ℝ)
    (hopen : ∀ O, openSum H O - openSum G O ≤ G O)
    (hq : 0 ≤ q) (hM : 0 < M) (ha : 0 ≤ η+q*b) (hb : η+q*b < M) :
    deriv (excess l η q M G H) b ≤
      q^2 * curve l η q M G b / (M-(η+q*b)) := by
  let x : C → ℝ := fun _ => (η+q*b)/M
  have hx : ProbVec x :=
    fun _ => ⟨div_nonneg ha hM.le,(div_le_one hM).mpr hb.le⟩
  have ht := sub_pos.mpr hb
  have hp := (product_probabilities hl.1 hx).1
  have h : (∑ O, mass l x O * openSum H O) -
      (∑ O, mass l x O * openSum G O) ≤ curve l η q M G b := by
    rw [← sum_sub_distrib]
    refine (sum_le_sum (s := univ) (fun O _ =>
      show mass l x O * openSum H O - mass l x O * openSum G O ≤ mass l x O * G O from
        by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (hopen O) (hp O))).trans_eq ?_
    exact product_law (z := x) hl.1 G
  have hc := ((slope_open hl H η q M b hM.ne' ht.ne').sub
    (slope_open hl G η q M b hM.ne' ht.ne')).const_mul q
  refine hc.deriv.le.trans ?_
  rw [← mul_sub]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (div_nonneg hq ht.le)) hq).trans_eq
  unfold curve
  ring

theorem excess_growth (hl : Full l) (G H : Finset C → ℝ)
    (hopen : ∀ O, openSum H O - openSum G O ≤ G O)
    (hq : 0 ≤ q) (hM : 0 < M) (hab : a ≤ b)
    (ha : 0 ≤ η+q*a) (hb : η+q*b < M) {E : ℝ}
    (hbound : ∀ t ∈ Set.Ioo a b, q^2 * curve l η q M G t ≤ E * (M-(η+q*t))) :
    excess l η q M G H b - excess l η q M G H a ≤ (b-a)*E := by
  rcases hab.eq_or_lt with h|h
  · simp [h]
  have hd : Differentiable ℝ (excess l η q M G H) :=
    ((curve_diff hl H η q M).sub (curve_diff hl G η q M)).const_mul q
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope _ h hd.continuous.continuousOn hd.differentiableOn
  have hlo : 0 ≤ η+q*t := ha.trans (add_le_add_right (mul_le_mul_of_nonneg_left ht.1.le hq) _)
  have hup : η+q*t < M := lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left ht.2.le hq) _) hb
  rw [mul_comm,← div_le_iff₀ (sub_pos.mpr h),← he]
  exact (excess_deriv_le hl G H hopen hq hM hlo hup).trans
    ((div_le_iff₀ (sub_pos.mpr hup)).mpr (hbound t ht))

variable [Fintype Ω] {f : Finset I → ℝ} {μ : Ω → ℝ}
theorem difference_growth (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hw : ∀ o, 0 ≤ μ o) (D : Ω → Finset I) (W : Finset I) (c : I → C)
    (T : Finset I) (hq : 0 ≤ q) (hM : 0 < M) (hab : a ≤ b)
    (ha : 0 ≤ η+q*a) (hb : η+q*b < M) {E : ℝ}
    (hbound : ∀ t ∈ Set.Ioo a b, q^2 * curve l η q M (law f μ D W c) t ≤ E * (M-(η+q*t))) :
    let Δ := excess l η q M (law f μ D W c) (added f μ D W c T)
    Δ b - Δ a ≤ (b-a)*E :=
  excess_growth hl _ _ (open_law_bound hf hn hw D W c T) hq hM hab ha hb hbound

omit [Fintype C] in
theorem difference_dense (hf : Submodular f) (hw : ∀ o, 0 ≤ μ o)
    {A B : Ω → Finset I} (W : Finset I) (c : I → C) (T : Finset I)
    (hs : ∀ o, A o ⊆ B o) (ht : ∀ o, Disjoint (B o \ A o) T)
    (hq : 0 ≤ q) (hb : 0 ≤ (η+q*b)/M ∧ (η+q*b)/M ≤ 1) :
    excess l η q M (law f μ B W c) (added f μ B W c T) b ≤
    excess l η q M (law f μ A W c) (added f μ A W c T) b := by
  have he (G H : Finset C → ℝ) : draw l (fun _ => (η+q*b)/M) (fun U => G U - H U) =
      curve l η q M G b - curve l η q M H b := by
    simpa only [curve,one_mul,neg_one_mul,← sub_eq_add_neg] using
      draw_linear (l := l) (z := fun _ => (η+q*b)/M) (f := G) (g := H) 1 (-1)
  unfold excess
  rw [← he,← he]
  exact mul_le_mul_of_nonneg_left (draw_mono (fun _ => hb) (dense_law hf hw W c T hs ht)) hq

end Tight.LocalBound
#print axioms Tight.LocalBound.curve_sandwich
#print axioms Tight.LocalBound.curve_DR
#print axioms Tight.LocalBound.excess_deriv_le
#print axioms Tight.LocalBound.difference_growth
#print axioms Tight.LocalBound.difference_dense
