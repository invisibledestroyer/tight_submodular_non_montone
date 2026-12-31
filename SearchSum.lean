import SearchExchange
import LocalMoves
import LocalBounds

noncomputable section
namespace Tight.SearchBound
open Finset LocalBound
variable {I C Ω : Type} [DecidableEq I] [Fintype I] [DecidableEq C] [Fintype C]
    [Nonempty C] [Fintype Ω]

lemma inj_sum (J : Finset I) (φ : I → I) (hi : Set.InjOn φ ↑J) (g : I → ℝ)
    (hg : ∀ i, 0 ≤ g i) : (∑ i ∈ J, g (φ i)) ≤ ∑ i, g i := by
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hg i)

lemma exchange_sum {L P D N : I → ℝ} (J : Finset I) (φ : I → I)
    (hi : Set.InjOn φ ↑J) {ν K V R β B ℓ n : ℝ} (hn : (Fintype.card I:ℝ) = n)
    (hν : 0 ≤ ν) (hβ : 0 ≤ R*β) (hb : 0 ≤ n*B) (hℓ : 0 ≤ n*ℓ)
    (hd : ∀ i, -ℓ ≤ L i) (hD : ∀ i, 0 ≤ D i) (hN : ∀ i, 0 ≤ N i)
    (hD' : ∑ i, D i ≤ R*K*V+n*ℓ) (hN' : ∑ i, N i ≤ R*K*V)
    (h : ∀ i ∈ J, (1-ν)*P i ≤ L (φ i)+ℓ + 2*ν*N i +
      2*ν*D (φ i) + 2*(n*B)*(R*β)) :
    (1-ν)*(∑ i ∈ J, P i) ≤ (∑ i, L i)+2*n*ℓ+2*ν*R*K*V+
      2*ν*(R*K*V+n*ℓ)+2*R*β*n^2*B := by
  have hL := inj_sum J φ hi (fun i => L i+ℓ) (fun i => by linarith only [hd i])
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,hn] at hL
  have h₁ := mul_le_mul_of_nonneg_left ((inj_sum J φ hi D hD).trans hD')
    (show 0 ≤ 2*ν by positivity)
  have hn₁ : ∑ i ∈ J, N i ≤ ∑ i, N i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hN i)
  have h₂ := mul_le_mul_of_nonneg_left (hn₁.trans hN') (show 0 ≤ 2*ν by positivity)
  have h₃ := mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_univ J) : (J.card:ℝ) ≤ Fintype.card I).trans_eq hn)
    (show 0 ≤ 2*(n*B)*(R*β) by positivity)
  have he := sum_le_sum h
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at he
  linarith only [h₁,h₂,h₃,he,hL,hℓ]

/-- A common finite law. Its weight includes the diagonal multiplier.
    The dense set and color bits are frozen while comparing all moves. -/
structure Law (I C Ω : Type) where
  μ : Ω → ℝ
  r : Ω → ℝ
  dense : Ω → Finset I
  colors : Ω → Finset C

namespace Law
variable (p : Law I C Ω) (f : Finset I → ℝ) (s : LocalMoves.State I C)

def Z (o : Ω) := sample (p.dense o) s.W s.c (p.colors o)
def Φ := avg p.μ (fun o => f (p.Z s o))
def P (i : I) := avg p.μ (fun o => p.r o * gain f (p.Z s o) i)
def L (z : I) := avg p.μ (fun o => loss f s.W (p.Z s o) z)
def T := avg p.μ (fun o => ∑ k : C, (f (p.Z s o) -
    f (sample (p.dense o) s.W s.c ((p.colors o).erase k))))

variable {A : Finset I → Prop} {ℓ : ℝ} (h : LocalMoves.Stable A (p.Φ f) ℓ s)
    (hd : ∀ o, Disjoint s.W (p.dense o))

omit [Fintype I] [Fintype C] [Nonempty C] in
include h hd in
lemma deletion (z : I) : -ℓ ≤ p.L f s z := by
  have he : p.L f s z = p.Φ f s - p.Φ f ⟨s.W.erase z,s.c⟩ := by
    simp only [L,Φ,avg,Z,loss,← sum_sub_distrib,← mul_sub]
    apply sum_congr rfl
    intro o _
    rw [sample_erase _ _ _ _ (hd o)]
  linarith only [he,h.erase z]

omit [Fintype I] in
include h hd in
lemma insertion (i z : I) (hi : i ∉ s.W.erase z) (hz : A (insert i (s.W.erase z))) :
    avg p.μ (fun o => fraction (p.colors o) * gain f (after s.W (p.Z s o) z) i -
      loss f s.W (p.Z s o) z) ≤ ℓ := by
  let G (o : Ω) (k : C) := f (sample (p.dense o) (insert i (s.W.erase z))
    (Function.update s.c i k) (p.colors o)) - f (p.Z s o)
  have he (o : Ω) : fraction (p.colors o) * gain f (after s.W (p.Z s o) z) i -
      loss f s.W (p.Z s o) z = (∑ k, G o k) / Fintype.card C := by
    rw [sub_eq_neg_add]
    exact (move_avg f _ _ _ _ (hd o) i z hi).symm
  have hm (k : C) : avg p.μ (fun o => G o k) ≤ ℓ := by
    have hp := h.put z i k hi hz
    simp only [Φ,avg,Z,← sum_sub_distrib,← mul_sub] at hp
    exact hp
  simp_rw [he]
  unfold avg
  simp only [← mul_div_assoc,← sum_div]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card C)]
  change avg p.μ (fun o => ∑ k, G o k) ≤ _
  rw [← av_sum p.μ univ G]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm ℓ] using
    sum_le_sum (s := univ) (fun k _ => hm k)

omit [Nonempty C] in
include hd in
lemma slope (hf : Compare.Submodular f) (hμ : ∀ o, 0 ≤ p.μ o) :
    ∑ z, p.L f s z ≤ p.T f s := by
  unfold L T
  rw [av_sum p.μ univ (fun o z => loss f s.W (p.Z s o) z)]
  apply mono hμ
  intro o
  rw [← sum_subset (subset_univ s.W) (fun i _ hi => loss_zero _ _ _ hi)]
  exact close_sum hf _ _ _ _ (hd o)

end Law
end Tight.SearchBound
#print axioms Tight.SearchBound.exchange_sum
#print axioms Tight.SearchBound.Law.insertion
#print axioms Tight.SearchBound.Law.slope
