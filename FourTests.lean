import Numerics
import Mathlib.Tactic.FieldSimp

/-! The exact optimum of the *limiting four-test game* of §11.
No assumption about all balanced certificates appears in this file. -/
open RatioBounds
namespace FourTests
noncomputable section
set_option maxHeartbeats 1500000

def χ : ℝ := 1-E
def r : ℝ := (1-τ)/(1+τ)
def score (A B D L a x : ℝ) : ℝ :=
  A*(1-a) + B*(2*x*(1-x)) + D*(a*(1-x^2)) + L*(2*χ*(1-x))

def simplex (A B D L : ℝ) : Prop :=
  0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ D ∧ 0 ≤ L ∧ A+B+D+L = 1

def box (a x : ℝ) : Prop := 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1/2

theorem params : 0 < r ∧ r < q ∧ q < 1/2 ∧ 0 < χ := by
  have ht := tauBounds
  have hq := qBounds
  have he := eBounds
  have h : 0 < 1+τ := by linarith
  have hr : r < 0.4 := by
    unfold r
    rw [div_lt_iff₀ h]
    linarith
  exact ⟨div_pos (by linarith) h, by linarith, by linarith, by unfold χ; linarith⟩

private theorem aux : χ*(3-2*q^2) = 1 := by
  have he := eBounds
  have hd : 0 < 2-2*E := by linarith
  have hn : 0 ≤ (2-3*E)/(2-2*E) := div_nonneg (by linarith) hd.le
  have hq : q^2*(2-2*E) = 2-3*E := by
    unfold q
    rw [Real.sq_sqrt hn, div_mul_cancel₀ _ hd.ne']
  unfold χ
  linarith only [hq]

theorem mixture (A B D L : ℝ) :
    β*score A B D L 0 q + (1-β)*score A B D L 1 r = β*(A+B+D+L) := by
  have ht := tauBounds
  have h : 0 < 1+τ := by linarith
  have hd : 0 < 1+6*τ+τ^2 := by linarith [sq_nonneg τ]
  have hm : β*(1+6*τ+τ^2) = 4*τ := div_mul_cancel₀ _ hd.ne'
  have h2 : (1-β)*(2*r*(1-r)) = β*(1-τ) := by
    unfold r
    field_simp [h.ne']
    linarith only [hm, congrArg (fun z => τ*z) hm]
  have h3 : (1-β)*(1-r^2) = β := by
    unfold r
    field_simp [h.ne']
    linarith only [hm]
  have h4 : 2*(1-β)*(1-r) = β*(1+τ) := by
    unfold r
    field_simp [h.ne']
    linarith only [hm]
  unfold τ at h2 h4
  unfold score
  linarith only [congrArg (fun z => B*z) h2, congrArg (fun z => D*z) h3,
    congrArg (fun z => L*χ*z) h4, congrArg (fun z => L*β*z) aux]

theorem lower (A B D L : ℝ) (hw : simplex A B D L) :
    ∃ a x, box a x ∧ β ≤ score A B D L a x := by
  obtain ⟨hr,hrq,hq,_⟩ := params
  have hb := betaBounds
  have he := mixture A B D L
  rw [hw.2.2.2.2, mul_one] at he
  by_cases h : β ≤ score A B D L 0 q
  · exact ⟨0, q, ⟨le_rfl, zero_le_one, by linarith, hq.le⟩, h⟩
  refine ⟨1,r,⟨zero_le_one, le_rfl, hr.le, by linarith⟩, ?_⟩
  by_contra! hn
  have h0 := mul_lt_mul_of_pos_left (lt_of_not_ge h) (by linarith : 0 < β)
  have h1 := mul_lt_mul_of_pos_left hn (by linarith : 0 < 1-β)
  linarith only [he,h0,h1]

private theorem tangent (a x : ℝ) :
    let B := χ*r
    let D := 2*χ*(q-r)
    let A := D*(1-q*r)
    let L := (1-2*q)*r
    score A B D L 0 q - score A B D L a x =
      2*B*(1-a)*(x-q)^2 + (2*B+D)*a*(x-r)^2 := by
  unfold score
  ring

theorem upper : ∃ A B D L, simplex A B D L ∧
    ∀ a x, box a x → score A B D L a x ≤ β := by
  obtain ⟨hr,hrq,hq,hχ⟩ := params
  let B := χ*r
  let D := 2*χ*(q-r)
  let A := D*(1-q*r)
  let L := (1-2*q)*r
  let S := A+B+D+L
  have hB : 0 < B := mul_pos hχ hr
  have hD : 0 < D := mul_pos (mul_pos (by norm_num) hχ) (sub_pos.mpr hrq)
  have hA : 0 < A := by
    have hqr : q*r < 1 := by nlinarith [mul_pos (show 0 < 1-q by linarith) hr]
    exact mul_pos hD (sub_pos.mpr hqr)
  have hL : 0 < L := mul_pos (by linarith) hr
  have hs : 0 < S := by unfold S; linarith
  have eq1 : score A B D L 0 q = score A B D L 1 r := by
    have ht : score A B D L 0 q - score A B D L 1 r =
        2*B*(1-1)*(r-q)^2 + (2*B+D)*1*(r-r)^2 := tangent 1 r
    simp only [sub_self, zero_mul, mul_zero, pow_two, add_zero] at ht
    exact sub_eq_zero.mp ht
  have eq2 : score A B D L 0 q = β*S := by
    have hm := mixture A B D L
    rw [← eq1] at hm
    unfold S
    linarith only [hm]
  refine ⟨A/S, B/S, D/S, L/S, ⟨(div_pos hA hs).le, (div_pos hB hs).le,
    (div_pos hD hs).le, (div_pos hL hs).le, ?_⟩, ?_⟩
  · rw [← add_div, ← add_div, ← add_div]
    exact div_self hs.ne'
  intro a x ha
  have ht : score A B D L 0 q - score A B D L a x =
      2*B*(1-a)*(x-q)^2 + (2*B+D)*a*(x-r)^2 := tangent a x
  have h0 := mul_nonneg (mul_nonneg (show 0 ≤ 2*B by linarith)
    (sub_nonneg.mpr ha.2.1)) (sq_nonneg (x-q))
  have h1 := mul_nonneg (mul_nonneg (show 0 ≤ 2*B+D by linarith)
    ha.1) (sq_nonneg (x-r))
  rw [show score (A/S) (B/S) (D/S) (L/S) a x = score A B D L a x / S by
    unfold score; ring, div_le_iff₀ hs]
  linarith only [eq2, ht, h0, h1]

/-- The least uniform upper bound achievable by a mixture is exactly β. -/
theorem optimum : IsLeast {v : ℝ | ∃ A B D L, simplex A B D L ∧
    ∀ a x, box a x → score A B D L a x ≤ v} β := by
  refine ⟨upper, ?_⟩
  rintro v ⟨A,B,D,L,hw,hv⟩
  obtain ⟨a,x,hax,hx⟩ := lower A B D L hw
  exact le_trans hx (hv a x hax)

end
end FourTests

#print axioms FourTests.optimum
