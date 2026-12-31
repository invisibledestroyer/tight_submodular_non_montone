import SearchSum
import ResidualExchange

/-! Sum the moves at an actual stable state. We only use the exceptional
event probability and a bound on its potential, not a factor n in front
of the ordinary part of the error. -/
noncomputable section
namespace Tight.SearchBound.Law
open Finset LocalBound
variable {I C Ω : Type} [DecidableEq I] [Fintype I] [DecidableEq C] [Fintype C]
    [Nonempty C] [Fintype Ω]
variable {p : Law I C Ω} {f : Finset I → ℝ} {s : LocalMoves.State I C}
    {A : Finset I → Prop} {ν η R K B V β ℓ d : ℝ}

omit [DecidableEq C] in
lemma frac_bounds (O : Finset C) : 0 ≤ fraction O ∧ fraction O ≤ 1 := by
  unfold fraction
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast card_le_univ O)⟩

lemma full_losses (hf : Compare.Submodular f) (hn : ∀ U, 0 ≤ f U) (Z W : Finset I) :
    (∑ z, max (loss f W Z z) 0) ≤ f Z := by
  rw [← sum_subset (subset_univ W) (fun z _ hz => by rw [loss_zero W Z z hz,max_self])]
  exact (losses hf hn W Z univ).1

/-- Equations (6.11) and (6.7) from stable moves, with no pairing assumption. -/
theorem stable_bound (M : Packing.Independent A)
    (stable : LocalMoves.Stable A (p.Φ f) ℓ s)
    (hf : Compare.Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hu : ∀ U, f U ≤ Fintype.card I * B)
    (hd : ∀ o, Disjoint s.W (p.dense o))
    (hμ : ∀ o, 0 ≤ p.μ o) (hr : ∀ o, 0 ≤ p.r o ∧ p.r o ≤ ν)
    (hb : avg p.μ (fun o => bad ν (p.r o) (fraction (p.colors o))) ≤ R*β)
    (hF : p.Φ f s ≤ R*K*V)
    (hν : 0 ≤ ν) (hsmall : 2*ν ≤ 1) (hR : 1 ≤ R) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hBV : B ≤ V) (hℓ : 0 ≤ (Fintype.card I:ℝ)*ℓ)
    (hstep : (Fintype.card I:ℝ)*ℓ ≤ ν*B)
    (hβ : 10*R*β*(Fintype.card I:ℝ)^2 ≤ ν) (hscale : 100*ν*R*(K+1) ≤ η)
    (J : Finset I) (hj : A J) (hmax : ∀ X, A X → X.card ≤ J.card)
    (hbase : d ≤ ∑ i ∈ J.filter (fun j => 0 < p.P f s j), p.P f s i) :
    d ≤ p.T f s + η*V/4 := by
  obtain ⟨_,φ,_,_,_,hinj,_,_,hnew,hins⟩ := M.pair_partial hj hmax stable.legal
  have hl := p.deletion f s stable hd
  have h1 := loss_bounds (I := I) (Y := fun o z => loss f s.W (p.Z s o) z)
    (m := fun o i => gain f (p.Z s o) i) hμ hF
    (fun o => full_losses hf hn _ _)
    (fun o => (losses hf hn s.W (p.Z s o) univ).2) hl
  have hbad : 0 ≤ R*β := (nn hμ (fun o => show
      0 ≤ bad ν (p.r o) (fraction (p.colors o)) by unfold bad; split <;> norm_num)).trans hb
  have hsize : 0 ≤ (Fintype.card I:ℝ)*B := mul_nonneg (Nat.cast_nonneg _) hB
  refine Compare.local_search hν hsmall hR hK hB hBV hℓ hstep hβ hscale hbase h1.1
    (p.slope f s hd hf hμ) ?_
  refine exchange_sum _ φ (hinj.mono (filter_subset _ _)) rfl hν hbad hsize hℓ hl
    (fun i => nn hμ (fun _ => le_max_right _ _)) (fun i => nn hμ (fun _ => le_max_right _ _))
    h1.2.1 h1.2.2 ?_
  intro i hi
  have hiJ := (mem_filter.mp hi).1
  have hs := p.insertion f s stable hd i (φ i) (hnew i hiJ) (hins i hiJ)
  apply per_move hν hsmall hsize hμ hr (fun o => frac_bounds (p.colors o)) _ _ _ hb hs
  · intro o
    exact (sub_le_self _ (hn _)).trans (hu _)
  · intro o
    unfold gain
    have ha := hu (after s.W (p.Z s o) (φ i))
    have hp := hn (insert i (after s.W (p.Z s o) (φ i)))
    linarith only [ha,hp]
  exact fun o => gain_after hf _ _ _ _

end Tight.SearchBound.Law
#print axioms Tight.SearchBound.Law.stable_bound
