import GridChange

noncomputable section
namespace Tight.FiniteLP.Mesh.Recipe
open Tight.Lift Tight.Saturation
variable {g : Mesh} (S : Recipe g) {q : ℚ} {C M δ : ℝ}

lemma data_q (q : ℚ) (u v : ℝ) : (S.data q u v).q = (q:ℝ) := g.q_zero q

lemma combine_error (hM : ∀ b, |Q S.B b| ≤ M) (hc : 0 ≤ C) (hq : (0:ℝ) ≤ q)
    {r v : ℝ} (hr : |r-v| ≤ C*q) (hv : |v| ≤ g.d*((3+M)*S.ε)) :
    |r| ≤ (S.data q (S.c₂ M) C).error := by
  rw [Data.error,S.data_q]
  change |r| ≤ 3*((g.d:ℝ)+1)*(S.c₂ M*(g.h+S.σ)+C*(q:ℝ))
  rw [S.c₂_eq]
  have hm := (abs_nonneg _).trans (hM 0)
  have ht : 0 ≤ (3+M)*S.ε := mul_nonneg (by linarith) S.eps_nn
  have h₁ : (g.d:ℝ) ≤ 3*((g.d:ℝ)+1) := by linarith only [Nat.cast_nonneg (α := ℝ) g.d]
  have h₂ : 1 ≤ 3*((g.d:ℝ)+1) := by linarith only [Nat.cast_nonneg (α := ℝ) g.d]
  have h₃ := mul_le_mul_of_nonneg_right h₁ ht
  have h₄ := le_mul_of_one_le_left (mul_nonneg hc hq) h₂
  have h₅ : |r| ≤ |r-v| + |v| := by simpa using abs_add_le (r-v) v
  linarith only [h₃,h₄,h₅,hr,hv]

lemma correction_bound (hM : ∀ b, |Q S.B b| ≤ M) (hc : S.Variation C)
    (hq : (0:ℝ) < q) (ht : (q:ℝ) ≤ 1/4) (x : X g.d) (hx : box (g.addPair q) x) :
    let A := S.data q (S.c₂ M) C
    |A.corr x| ≤ A.error ∧ ∀ i j, |entry A.corr x i j| ≤ A.error ∧
      (¬controlled A.p A.B x i j → entry A.corr x i j = 0) := by
  obtain ⟨hv,hh⟩ := hc.2 q hq.le ht q x hx
  obtain ⟨hv',hh'⟩ := S.ref_bound hM hx
  dsimp only
  rw [← S.corr_cast]
  refine ⟨S.combine_error hM hc.1 hq.le hv hv',fun i j =>
    ⟨S.combine_error hM hc.1 hq.le (hh i j) (hh' i j),?_⟩⟩
  change ¬controlled (g.addPair q) S.B x i j → _
  rw [controlled,g.proj_eq,not_or,not_le]
  rintro ⟨hr,hn⟩
  rw [entry_local (S.local_tail ht hr)]
  apply S.ref_zero hr i j
  by_contra! h
  exact hn h

def margin := cstar g.d S.μ S.B * S.τ

lemma margin_pos : 0 < S.margin :=
  mul_pos (mul_pos (pow_pos S.hμ _) (Real.exp_pos _)) S.ht

structure Small (δ M : ℝ) : Prop where
  cp : 3/S.μ*S.η ≤ δ/8
  eta : 5*S.η ≤ δ/4
  pad : S.K*(1+g.d)/S.B ≤ δ/8
  tau : 3*S.τ ≤ δ/8
  kappa : S.κ ≤ δ/8
  grid : S.ε ≤ δ/8
  dense : 3*((g.d:ℝ)+1)*((3+M)*S.ε) ≤ S.margin/8
  rho : S.C*S.ρ ≤ S.margin/4

theorem estimates (hM : ∀ b, |Q S.B b| ≤ M) (hc : S.Variation C)
    (hs : S.Small δ M) (hq : (0:ℝ) < q) (ht : (q:ℝ) ≤ 1/4)
    (h₁ : 3*((g.d:ℝ)+1)*C*q ≤ S.margin/8) (h₂ : (q:ℝ)*S.N ≤ δ/8) :
    Estimates (S.data q (S.c₂ M) C) (g.alpha:ℝ) δ := by
  have hq' : (q:ℝ) < 1 := by linarith
  have hp := g.pair_valid hq hq'
  have hsc := S.table.scales
  have hμ' : S.μ ≤ 1 := S.hp.trans g.minRate_lt.le
  have hl : (2:ℝ) ≤ g.L := by exact_mod_cast g.hL
  have ha : (g.alpha:ℝ) ≤ 1 := by exact_mod_cast g.alpha_bounds.2
  refine ⟨hp,S.hμ,hμ',g.pair_floor q S.hp,S.budget.nn,S.hB,S.ht,S.hk,S.hr,
    hsc.he,hsc.he',hl,ha,div_nonneg (by norm_num) S.hμ.le,
    S.values q _ _,S.candidate q _ _ hq hq',S.witness_bound q _ _,
    S.smooth_V,smooth_first _ _ _,smooth_second _ _,?_,?_,?_,
    S.correction_bound hM hc hq ht,(fun x _ => entry_second _ _ x),hs.cp,hs.eta,hs.pad,hs.tau,hs.kappa,
    ?_,?_,hs.rho,?_,?_⟩
  · rw [← S.corr_cast]
    exact S.smooth_corr _
  · exact fun w _ i => (transverse_deriv (Lift.rates (g.addPair q)) S.V S.smooth_V w i).differentiableAt
  · exact fun x hx i j => S.first hp hx i j
  · exact (S.grid_error q (S.c₂ M) C).le.trans hs.grid
  · change 3*((g.d:ℝ)+1)*S.c₂ M*(g.h+S.σ) ≤ S.margin/8
    rw [mul_assoc,S.c₂_eq]
    exact hs.dense
  · rw [S.data_q]
    exact h₁
  · rw [S.data_q]
    exact h₂

end Tight.FiniteLP.Mesh.Recipe
#print axioms Tight.FiniteLP.Mesh.Recipe.correction_bound
#print axioms Tight.FiniteLP.Mesh.Recipe.estimates
