import ProductTop

noncomputable section
namespace Tight.Sampling
open Finset Tight.Compare
variable {I : Type} [DecidableEq I] [Fintype I]

/-- Supporting planes at y on the two comparable segments 0..y and y..z. -/
lemma draw_scale {l : List I} {f : Finset I → ℝ} {y z : I → ℝ} {K : ℝ}
    (hl : Full l) (hf : Submodular f) (hn : ∀ S, 0 ≤ f S) (hz : ProbVec z)
    (hy : ProbVec y) (hk : 1 ≤ K) (he : ∀ i, z i = K * y i) :
    draw l z f ≤ K * draw l y f := by
  have h₀ : ProbVec (0 : I → ℝ) := fun _ => ⟨le_rfl,zero_le_one⟩
  have h₁ := (draw_tangent hl hf h₀ hy (fun i => (hy i).1)).1
  simp only [Pi.zero_apply,sub_zero] at h₁
  have h₂ := (draw_tangent hl hf hy hz (fun i =>
    (le_mul_of_one_le_left (hy i).1 hk).trans_eq (he i).symm)).2
  have e : (∑ i, (z i - y i) * partialValue l f y i) =
      (K-1) * ∑ i, y i * partialValue l f y i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [he]
    ring
  rw [e] at h₂
  have h₃ := h₁.trans (sub_le_self _ (draw_nonneg hn h₀))
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hk)]

end Tight.Sampling

namespace Tight.FiniteLP
open Tight.Sampling Tight.Compare
variable {I : Type} [DecidableEq I] [Fintype I]

def Point.Bounded (u : Point I) (l : List I) (f : Finset I → ℝ) (V : ℝ) : Prop :=
  ∀ y : I → ℚ, (∀ e, 0 ≤ y e ∧ y e ≤ u.x e) → draw l (fun e => y e) f ≤ V

namespace Stage
variable (s : Stage) (u : Point I) (l : List I) (f : Finset I → ℝ)

lemma K_one : 1 ≤ s.g.Kpass := by linarith only [s.g.Kpass_L,s.g.L_pos]

omit [Fintype I] in
lemma base_box (X : s.g.Diag) : ProbVec (s.base u X) := by
  rw [← s.product_diag u ∅]
  exact (s.product u ∅).raw _

lemma scale_top (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    {V : ℝ} (hb : u.Bounded l f V) :
    draw l (s.base u s.g.topDiag) f ≤ (s.g.Kpass:ℝ)*V := by
  let z := fun e => s.y s.g.topDiag (u.x e) / s.g.Kpass
  have hk := s.g.Kpass_pos
  have hz (e : I) : 0 ≤ z e ∧ z e ≤ u.x e := by
    refine ⟨div_nonneg (s.bias_range _ (u.lo e) true false).1 hk.le, (div_le_iff₀ hk).mpr ?_⟩
    rw [mul_comm]
    exact (s.bias_scaled _ (u.lo e) (u.hi e) true).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (u.lo e))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb z hz) (by exact_mod_cast hk.le))
  apply draw_scale hl hf hn (s.base_box u _) _ (by exact_mod_cast s.K_one)
  · intro e
    simp only [base,z,Rat.cast_div]
    rw [mul_div_cancel₀ _ (by exact_mod_cast hk.ne')]
  intro e
  dsimp only
  exact_mod_cast And.intro (hz e).1 ((hz e).2.trans (u.hi e))

end Stage
end Tight.FiniteLP
#print axioms Tight.Sampling.draw_scale
#print axioms Tight.FiniteLP.Stage.scale_top
