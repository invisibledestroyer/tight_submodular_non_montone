import GridCore

/-! K is chosen using only the uniform first-derivative bound and the fixed
one-dimensional transition. -/
noncomputable section
namespace Tight.FiniteLP.Mesh
open Tight.Saturation Set Real
variable {g : Mesh} {η σ B κ μ ε E a K M₂ M₃ : ℝ} {x : g.Space}

structure PadBudget (μ E K : ℝ) : Prop where
  nn : 0 ≤ K
  sufficient : ∃ M₂ M₃, Bounds M₂ M₃ ∧ E*M₂ ≤ K*μ ∧ E*(3*M₂+M₃) ≤ K*exp (-3)

theorem pad_budget (hμ : 0 < μ) (E : ℝ) : ∃ K, PadBudget μ E K := by
  obtain ⟨M₂,M₃,h⟩ := exists_bounds
  let K := max 0 (max (E*M₂/μ) (E*(3*M₂+M₃)/exp (-3)))
  exact ⟨K,le_max_left _ _,M₂,M₃,h,
    (div_le_iff₀ hμ).mp ((le_max_left _ _).trans (le_max_right _ _)),
    (div_le_iff₀ (exp_pos _)).mp ((le_max_right _ _).trans (le_max_right _ _))⟩

def axisWeight (g : Mesh) (k : Fin g.d × Bool) : ℝ :=
  if k.2 then g.p k.1 else 1 - (g.p k.1 : ℝ)

lemma axisWeight_ge (hμ : μ ≤ g.minRate) (k : Fin g.d × Bool) : μ ≤ g.axisWeight k := by
  unfold axisWeight
  split
  · exact hμ.trans (g.minRate_le _).1
  exact hμ.trans (g.minRate_le _).2

def charge (g : Mesh) (K B r : ℝ) : g.Axis → g.Axis → ℝ
  | none, none => K * exp (-(r/B)) * (1/B)^2
  | none, some k | some k, none => K * g.axisWeight k * (1/B)
  | some _, some _ => 0

namespace Ready
variable (h : g.Ready μ η σ B κ ε E)
include h

lemma mixed_cost (hμ : μ ≤ g.minRate) (hb : 2 < B) (hk : PadBudget μ E K)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : extended x)
    (i j : g.Axis) (k : Fin g.d × Bool) (he : (i = none ∧ j = some k) ∨ (i = some k ∧ j = none)) :
    g.Uentry η σ B κ a x i j ≤ K * g.axisWeight k * (1/B) := by
  have hB : 0 < B := by linarith
  obtain ⟨M₂,M₃,hm,hw,_⟩ := hk.sufficient
  obtain ⟨hu,hv⟩ := h.p2_sign hB hx i j
  obtain ⟨hp,hp'⟩ := P_range B (x none)
  have hd := (h.d_est _ (hx.region hB)).2.1 k.1 k.2
  rw [h.mixed_entry hB a x i j k he,← sub_nonpos]
  exact Curvature.mixed_sign ha ha' hp hp' hu hv (hm.q B hB _) hd (by positivity)
    (hw.trans (mul_le_mul_of_nonneg_left (axisWeight_ge hμ k) hk.nn))

lemma pure_cost (hb : 2 < B) (hk : PadBudget μ E K)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : extended x) :
    g.Uentry η σ B κ a x none none ≤ K * exp (-((a+x none)/B)) * (1/B)^2 := by
  have hB : 0 < B := by linarith
  rw [h.pure_entry hB]
  by_cases ht : x none ∈ Icc B (2*B)
  · obtain ⟨M₂,M₃,hm,_,hw⟩ := hk.sufficient
    have hs : (a+x none)/B ≤ 3 := (div_le_iff₀ hB).mpr (by linarith only [ht.2,ha',hb])
    have hc := hw.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hs)) hk.nn)
    obtain ⟨hu,hv⟩ := h.p2_sign hB hx none none
    obtain ⟨hp,hp'⟩ := P_range B (x none)
    obtain ⟨hd,_,he⟩ := h.d_est _ (hx.region hB)
    have ht' : B ≤ cut B x none := ψ_ge hB ht.1
    have hn := he ht'
    rw [div_eq_mul_one_div E B] at hn
    rw [← sub_nonpos]
    exact Curvature.pure_sign ha ha' hp hp' hu hv (h.positive_b _ (hx.region hB)) (Q_sign hB _)
      (hm.q B hB _) (hm.r B hB _) hn (by rwa [abs_of_nonneg (h.d_nn _)]) hc
  · obtain ⟨hq,hr⟩ := off hB ht
    rw [hq,hr]
    simp only [zero_mul,mul_zero,add_zero]
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h.mix_sign hB ha ha' hx none none)).trans
      (mul_nonneg (mul_nonneg hk.nn (exp_pos _).le) (sq_nonneg _))

lemma entry_cost (hμ : μ ≤ g.minRate) (hb : 2 < B) (hk : PadBudget μ E K)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : extended x) (i j : g.Axis) :
    g.Uentry η σ B κ a x i j ≤ g.charge K B (a+x none) i j := by
  have hB : 0 < B := by linarith
  rcases i with _|i <;> rcases j with _|j
  · exact h.pure_cost hb hk ha ha' hx
  · exact h.mixed_cost hμ hb hk ha ha' hx _ _ j (.inl ⟨rfl,rfl⟩)
  · exact h.mixed_cost hμ hb hk ha ha' hx _ _ i (.inr ⟨rfl,rfl⟩)
  rw [h.dense_entry hB]
  exact h.mix_sign hB ha ha' hx _ _

end Ready
end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.pad_budget
#print axioms Tight.FiniteLP.Mesh.Ready.entry_cost
