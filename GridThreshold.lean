import GridAssembly

noncomputable section
namespace Tight.FiniteLP.Mesh
variable {μ η σ B κ ε E H : ℝ}

lemma long_enough (hB : 2 < B) (hμ : 0 < μ) (he : 0 < η) (hk : 0 < κ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      reachEnd η B < L ∧ lengthCost μ η B ≤ κ*(L-reachEnd η B) := by
  have ha : 0 < reachEnd η B := by linarith only [reachEnd_le hB he,hB]
  have hn : 0 < lengthCost μ η B := by unfold lengthCost; positivity
  obtain ⟨L₀,hL₀⟩ := exists_nat_gt (reachEnd η B + lengthCost μ η B / κ)
  refine ⟨L₀,fun L hl => ?_⟩
  have hl' : (L₀ : ℝ) ≤ L := by exact_mod_cast hl
  constructor
  · linarith only [hl',hL₀, div_pos hn hk]
  · rw [mul_comm,← div_le_iff₀ hk]
    linarith only [hl',hL₀]

lemma narrow_enough (hμ : 0 < μ) (he : 0 < η) (he' : η < 1/8)
    (hH : 0 ≤ H) (hk : 0 < κ) (hε : 0 < ε) :
    ∃ σ : ℝ, Widths η σ ∧ ∃ m₀ : ℕ, ∀ g : Mesh, m₀ ≤ g.m →
      g.h ≤ η/32 ∧ 48/(η*μ^2)*(g.h+σ) ≤ ε ∧ H*(g.h+σ) ≤ min ε (κ/2) := by
  let K := 48/(η*μ^2)
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨σ,hs,hs'⟩ := exists_between
    (show 0 < min (η/32) (min ε (κ/2) / (2*(H+K))) by positivity)
  obtain ⟨hp,hq⟩ := lt_min_iff.mp hs'
  have ht := (lt_div_iff₀ (show 0 < 2*(H+K) by positivity)).mp hq
  obtain ⟨m₀,hm⟩ := exists_nat_gt (1/σ)
  refine ⟨σ,⟨he,he',hs,by linarith only [hp,he]⟩,m₀,fun g hg => ?_⟩
  have hh : g.h ≤ σ := by
    rw [h,div_le_iff₀ g.mpos,mul_comm,← div_le_iff₀ hs]
    exact hm.le.trans (by exact_mod_cast hg)
  have hb : (H+K)*(g.h+σ) ≤ min ε (κ/2) := by
    apply le_trans _ ht.le
    nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ H+K by positivity)]
  have hh' := add_nonneg g.h_pos.le hs.le
  exact ⟨hh.trans hp.le,
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hH) hh').trans (hb.trans (min_le_left _ _)),
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK.le) hh').trans hb⟩

/-- E only depends on the dimension and the outer smoothing width. After B, κ,
and both error budgets are fixed, one width works on the entire cofinal set. -/
theorem prepared (d : ℕ) (hμ : 0 < μ) (he : 0 < η) (he' : η < 1/8) (hs : 3*η ≤ μ) :
    ∃ E : ℝ, 0 < E ∧ ∀ B : ℝ, 2 < B → ∀ κ ε : ℝ, 0 < κ → 0 < ε →
      ∃ (σ : ℝ) (L₀ m₀ : ℕ), 0 < σ ∧ ∀ g : Mesh, g.d = d →
        μ ≤ g.minRate → L₀ ≤ g.L → m₀ ≤ g.m → g.Ready μ η σ B κ ε E := by
  obtain ⟨E,hE,hD⟩ := controlD d he
  refine ⟨E,hE,?_⟩
  intro B hB κ ε hk hε
  obtain ⟨H,hH,hdiag⟩ := controlDiag d hμ he hB
  obtain ⟨L₀,hL⟩ := long_enough hB hμ he hk
  obtain ⟨σ,hw,m₀,hm⟩ := narrow_enough hμ he he' hH hk hε
  refine ⟨σ,L₀,m₀,hw.hs,?_⟩
  intro g hd hp hl hn
  obtain ⟨ha,hb⟩ := hL g.L hl
  obtain ⟨hc,hg,hh⟩ := hm g hn
  subst d
  exact ready_of_bounds hw hB hμ hp hs hc ha hD hdiag hb hg hh

end Tight.FiniteLP.Mesh
#print axioms Tight.FiniteLP.Mesh.prepared
