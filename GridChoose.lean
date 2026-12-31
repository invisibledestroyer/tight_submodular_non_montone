import GridCorrection

noncomputable section
namespace Tight.FiniteLP.Mesh
open Tight.Lift Tight.Saturation
variable {g : Mesh} {μ η σ B κ ε E K τ δ M : ℝ}

lemma shrink (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ ∀ t : ℝ, 0 < t → t ≤ s → a*t ≤ r := by
  refine ⟨r/(|a|+1),by positivity,?_⟩
  intro t ht h
  have hl := (le_div_iff₀ (by positivity : 0 < |a|+1)).mp h
  linarith only [hl,mul_le_mul_of_nonneg_right (le_abs_self a) ht.le,ht]

lemma choose_eta (hμ : 0 < μ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η < 1/8 ∧ 3*η ≤ μ ∧ 3/μ*η ≤ δ/8 ∧ 5*η ≤ δ/4 := by
  obtain ⟨s,hs,h⟩ := shrink (3/μ) (show 0 < δ/8 by positivity)
  obtain ⟨η,he,hw⟩ := exists_between (show 0 < min (min (1/8:ℝ) (μ/3)) (min s (δ/20)) by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hw
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₁
  obtain ⟨h₅,h₆⟩ := lt_min_iff.mp h₂
  exact ⟨η,he,h₃,by linarith,h _ he h₅.le,by linarith⟩

lemma choose_B (d : ℕ) (K : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 2 < B ∧ K*(1+d)/B ≤ δ/8 := by
  obtain ⟨B,hB⟩ := exists_gt (max 2 (K*(1+d)/(δ/8)))
  obtain ⟨hb,he⟩ := max_lt_iff.mp hB
  refine ⟨B,hb,?_⟩
  rw [div_le_iff₀ (show 0 < B by linarith),mul_comm (δ/8)]
  exact (div_lt_iff₀ (by positivity : 0 < δ/8)).mp he |>.le

lemma choose_error (d : ℕ) (hδ : 0 < δ) (hμ : 0 < μ) (ht : 0 < τ) (hB : 0 < B) :
    ∃ M ε : ℝ, (∀ b, |Q B b| ≤ M) ∧ 0 < ε ∧ ε ≤ δ/8 ∧
      3*((d:ℝ)+1)*((3+M)*ε) ≤ cstar d μ B * τ / 8 := by
  obtain ⟨M₂,M₃,h⟩ := exists_bounds
  let M := M₂ * (1/B)
  have hM (b : ℝ) : |Q B b| ≤ M := h.q B hB b
  have hh : 0 < cstar d μ B * τ / 8 := by unfold cstar; positivity
  obtain ⟨s,hs,hc⟩ := shrink (3*((d:ℝ)+1)*(3+M)) hh
  let ε := min s (δ/8)
  have he : 0 < ε := by unfold ε; positivity
  exact ⟨M,ε,hM,he,min_le_right _ _,by rw [← mul_assoc]; exact hc _ he (min_le_left _ _)⟩

lemma Ready.relax (h : g.Ready μ η σ B (κ/2) ε E) (hk : 0 < κ) :
    g.Ready μ η σ B κ ε E := by
  refine ⟨h.scales,h.smooth,h.smoothD,h.nonneg,h.hess,h.d_nn,h.d_part,h.d_est,h.candidate,
    h.witness,?_,?_,h.dense⟩
  · intro x hx
    linarith only [h.positive_b x hx,hk]
  intro w hw
  linarith only [h.match_b w hw,hk]

lemma Recipe.choose_q (S : Recipe g) (hδ : 0 < δ) (C : ℝ) :
    ∃ q : ℚ, (0:ℝ) < q ∧ (q:ℝ) ≤ 1/4 ∧ 3*((g.d:ℝ)+1)*C*q ≤ S.margin/8 ∧
      (q:ℝ)*S.N ≤ δ/8 := by
  obtain ⟨s,hs,hs'⟩ := shrink (3*((g.d:ℝ)+1)*C)
    (show 0 < S.margin/8 from div_pos S.margin_pos (by norm_num))
  obtain ⟨u,hu,hu'⟩ := shrink S.N (show 0 < δ/8 by positivity)
  obtain ⟨q,hq,ht⟩ := exists_rat_btwn
    (show 0 < min (1/4:ℝ) (min s (min u (1/(4*S.B)))) by
      have hb := S.hB
      positivity)
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht
  obtain ⟨ht₃,ht₄⟩ := lt_min_iff.mp ht₂
  exact ⟨q,hq,ht₁.le,hs' _ hq ht₃.le,by rw [mul_comm]; exact hu' _ hq (lt_min_iff.mp ht₄).1.le⟩

lemma Recipe.finish (S : Recipe g) (hδ : 0 < δ) (hM : ∀ b, |Q S.B b| ≤ M)
    (hs : S.Small δ M) (hl : S.Slack) :
    ∃ A : Data g.d, Estimates A (g.alpha:ℝ) δ := by
  obtain ⟨C,hC⟩ := S.variation hl
  obtain ⟨q,hq,ht,ha,hb⟩ := S.choose_q hδ C
  exact ⟨_,S.estimates hM hC hs hq ht ha hb⟩

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.Recipe.finish
