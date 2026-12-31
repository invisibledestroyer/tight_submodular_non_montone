import GridChoose

/-! Uniform thresholds over all admissible meshes with fixed p. Only parameters
of the smooth certificate (not those of the LP) are selected after fixing a mesh. -/
noncomputable section
namespace Tight.FiniteLP
open Tight.Lift Tight.Saturation
namespace Mesh
variable {g : Mesh} {μ η σ B κ ε E K τ δ M : ℝ}

lemma complete_grid (hδ : 0 < δ) (hμ : 0 < μ) (hp : μ ≤ g.minRate) (hb : 2 < B)
    (hk : 0 < κ) (ht : 0 < τ) (hbgt : PadBudget μ E K)
    (hM : ∀ b, |Q B b| ≤ M) (hr : g.Ready μ η σ B (κ/2) ε E)
    (h₁ : 3/μ*η ≤ δ/8) (h₂ : 5*η ≤ δ/4) (h₃ : K*(1+g.d)/B ≤ δ/8)
    (h₄ : 3*τ ≤ δ/8) (h₅ : κ ≤ δ/8) (h₆ : ε ≤ δ/8)
    (h₇ : 3*((g.d:ℝ)+1)*((3+M)*ε) ≤ cstar g.d μ B * τ / 8) :
    ∃ A : Data g.d, Estimates A (g.alpha:ℝ) δ := by
  have h := hr.relax hk
  obtain ⟨N,C,hc⟩ := h.compact_costs (by linarith only [hb])
  have hm : 0 < cstar g.d μ B * τ / 4 := by unfold cstar; positivity
  obtain ⟨ρ,hρ,hρ'⟩ := shrink C hm
  let S : Recipe g := ⟨μ,η,σ,B,κ,ε,E,K,τ,N,C,ρ,hμ,hp,hb,hk,ht,hρ,h,hbgt,hc⟩
  have hs : S.Small δ M := ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,hρ' ρ hρ le_rfl⟩
  apply S.finish hδ hM hs
  intro w hw
  change g.Dsmooth η σ (dup w) < part (g.Gsmooth η σ) none (dup w) + κ/2
  linarith only [hr.match_b w hw,hk]

end Mesh

open Mesh

/-- Section 9.5 with independent L,m thresholds and the solver's actual objective. -/
theorem Densities.estimates (P : Densities) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ m₀ : ℕ, ∀ g : Mesh, g.dens = P → L₀ ≤ g.L → m₀ ≤ g.m →
      ∃ A : Data g.d, Estimates A (g.alpha:ℝ) δ := by
  obtain ⟨η,he,he',hs,h₁,h₂⟩ := choose_eta P.rate_pos hδ
  obtain ⟨E,_,h⟩ := P.prepared he he' hs
  obtain ⟨K,hK⟩ := pad_budget P.rate_pos E
  obtain ⟨B,hB,h₃⟩ := choose_B P.d K hδ
  let τ := δ/24
  let κ := δ/8
  have ht : 0 < τ := by unfold τ; positivity
  have hk : 0 < κ := by unfold κ; positivity
  have h₄ : 3*τ ≤ δ/8 := by unfold τ; linarith
  obtain ⟨M,ε,hM,hε,h₆,h₇⟩ := choose_error P.d hδ P.rate_pos ht
    (show 0 < B by linarith only [hB])
  obtain ⟨σ,L₀,m₀,_,hg⟩ := h B hB (κ/2) ε (half_pos hk) hε
  refine ⟨L₀,m₀,?_⟩
  intro g hd hl hm
  have hr := hg g hd hl hm
  have hdim : g.d = P.d := congrArg Densities.d hd
  have hp : (P.rate:ℝ) ≤ g.minRate := by rw [← hd]; exact le_rfl
  rw [← hdim] at h₃ h₇
  exact complete_grid hδ P.rate_pos hp hB hk ht hK hM hr h₁ h₂ h₃ h₄ le_rfl h₆ h₇

theorem Densities.exists_estimates (P : Densities) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Mesh, g.dens = P ∧ ∃ A : Data g.d, Estimates A (g.alpha:ℝ) δ := by
  obtain ⟨l,n,h⟩ := P.estimates hδ
  obtain ⟨hp,hl,hm⟩ := P.cofinal l n
  exact ⟨P.beyond l n,hp,h _ hp hl hm⟩

end Tight.FiniteLP
#print axioms Tight.FiniteLP.Densities.estimates
#print axioms Tight.FiniteLP.Densities.exists_estimates
