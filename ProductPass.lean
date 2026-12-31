import ProductScale

namespace Tight.FiniteLP
open Tight.Sampling Tight.Compare Finset
variable {I : Type} [DecidableEq I] [Fintype I]

def Mesh.candidates (g : Mesh) := univ.filter g.candidate

lemma Mesh.candidates_ne (g : Mesh) : g.candidates.Nonempty :=
  ⟨g.origin,mem_filter.mpr ⟨mem_univ _,g.candidate_zero⟩⟩

namespace Stage
variable (s : Stage) (u : Point I) (l : List I) (f : Finset I → ℝ)

noncomputable section

def reward := s.g.candidates.sup' s.g.candidates_ne fun X => draw l (s.base u X) f

def meanDir : I → ℝ :=
  direction (s.grid u ∅ l f 0 (s.price u l f)) s.g.weights (s.ξ:ℝ)

lemma reward_mem :
    ∃ X : s.g.Diag, s.g.candidate X ∧ s.reward u l f = draw l (s.base u X) f := by
  obtain ⟨X,hX,h⟩ := exists_mem_eq_sup' s.g.candidates_ne
    (fun X => draw l (s.base u X) f)
  exact ⟨X,(mem_filter.mp hX).2,h⟩

lemma ordinary (O : Finset I) (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (r : s.g.Normal) :
    0 ≤ (s.grid u O l f (s.reward u l f) (s.price u l f)).ordinary r := by
  apply (s.product u O).ordinary hl hf hn _ r
  intro X hc
  change draw l ((s.product u O).prob X.val) f ≤ _
  rw [s.product_diag]
  exact le_sup' (fun X => draw l (s.base u X) f) (mem_filter.mpr ⟨mem_univ _,hc⟩)

theorem randomized (O : Finset I) (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    {V : ℝ} (hv : 0 ≤ V) (hb : u.Bounded l f V) :
    (s.g.alpha:ℝ)*(1-s.η)*f (s.retained u O) ≤
      s.reward u l f + (∑ i, s.meanDir u l f i * (vertex O i - u.real i)) + s.η*V/10 := by
  let t := s.reward u l f
  let π := s.price u l f
  let a := s.grid u O l f t π
  have h := s.top_bounds u l f hl hf hn hv (s.scale_top u l f hl hf hn hb) O
  have ht : (∑ i, π i * vertex O i) ≤ a.top := h.1.trans_eq (s.top_eq u l f O t π).symm
  have hc : budget s.g.weights * (s.g.kpass s.η:ℝ) ≤ (s.η:ℝ)/10 := by
    rw [s.g.weights_budget]
    exact_mod_cast s.budget_step.le
  exact randomized_pass a s.g.weights
    (s.g.rows_identity _ _ _ _ _ _) (by exact_mod_cast s.g.alpha_bounds.1)
    (by exact_mod_cast (s.g.kpass_pos s.pos).le) hv hc
    (s.witness u O hl hf hn) le_rfl (s.ordinary u l f O hl hf hn)
    (s.arms u O l f t π) (s.sparse_shift u O l f t π hl hf)
    (s.sparse_slope u O l f t π) ht h.2

end
end Stage
end Tight.FiniteLP
#print axioms Tight.FiniteLP.Stage.randomized
