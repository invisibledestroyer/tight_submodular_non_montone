import GridFine
import LiftMain3

/-! Proposition 4 in the quantifiers of (3.2). -/
namespace Tight.FiniteLP
open Tight.Lift Tight.Certificate

theorem estimate_floor {d : ℕ} {A : Data d} {t δ : ℝ} (E : Estimates A t δ)
    (hδ : 0 < δ) (hδ' : δ < 1/2) : C - 2*δ ≤ t := by
  have hw := E.witness_lower hδ
  have hp : 0 < A.F (witness d) := by linarith
  let M := t + 6*δ/8
  have hm : 0 ≤ M := by
    have hf : feasible A.p 0 := by
      intro i
      refine ⟨le_rfl,?_⟩
      split
      · exact zero_le_one
      exact (E.hp i).1.le
    exact (E.nonneg _ (T_feasible E.hp hf)).trans (E.diagonal_upper _ hf)
  have h : C * A.F (witness d) ≤ M := by
    apply Grid.floor_of_witness glb
    intro b hb
    apply score_below hm hp hb
    intro ε he
    obtain ⟨m,u,hr,hu,w,hf,hm'⟩ :=
      approx_scores d A.p A.F E.hp E.smooth E.nonneg E.signs
        (fun w h i => A.balance w i (E.transverse w h i)) hp ε he
    have hv : A.F (T A.p w) ≤ M := E.diagonal_upper w hf
    exact ⟨m,u,hr,hu,by linarith only [hv,(abs_le.mp hm').2]⟩
  unfold M at h
  linarith only [h,mul_le_mul_of_nonneg_left hw C_pos.le,
    mul_le_mul_of_nonneg_right Certificate.le_one hδ.le,hδ]

/-- Both thresholds depend on the density list and the error only. -/
theorem Densities.liminf (P : Densities) {ε : ℝ} (he : 0 < ε) :
    ∃ L₀ m₀ : ℕ, ∀ g : Mesh, g.dens = P → L₀ ≤ g.L → m₀ ≤ g.m →
      C - ε ≤ (g.alpha:ℝ) := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (show 0 < min (ε/2) (1/2:ℝ) by positivity)
  obtain ⟨hl,hu⟩ := lt_min_iff.mp hδ'
  obtain ⟨L₀,m₀,h⟩ := P.estimates hδ
  refine ⟨L₀,m₀,?_⟩
  intro g hp hL hm
  obtain ⟨A,hA⟩ := h g hp hL hm
  exact (by linarith only [hl] : C - ε ≤ C - 2*δ).trans (estimate_floor hA hδ hu)

end Tight.FiniteLP
#print axioms Tight.FiniteLP.Densities.liminf
