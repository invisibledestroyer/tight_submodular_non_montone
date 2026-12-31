import SearchStable
import StageWeight
import LocalMoveStage

/-! Discharge the (6.7) estimate for the actual finite search rule. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Finset Tight.Greedy Tight.SearchBound Tight.LocalMoves
variable {n : ℕ} {Ω C : Type} [Fintype Ω] [Fintype C] [DecidableEq C] [Nonempty C]
    [Encodable C] (s : Stage)

def βsearch (n : ℕ) : ℝ :=
  (s.g.nu s.η:ℝ) / (10*(s.g.Rpass s.η:ℝ)*(n:ℝ)^2)

lemma R_one : 1 ≤ (s.g.Rpass s.η:ℝ) := by
  exact_mod_cast (show (1:ℚ) ≤ s.g.Rpass s.η from
    le_add_of_nonneg_right (div_nonneg s.g.B_pos.le s.pos.le))

lemma ν_nonneg : 0 ≤ (s.g.nu s.η:ℝ) := by exact_mod_cast (s.g.nu_pos s.pos).le
lemma ν_small : 2*(s.g.nu s.η:ℝ) ≤ 1 := by
  exact_mod_cast (show 2 * s.g.nu s.η ≤ 1 by linarith only [s.nu_le,s.small])

lemma ν_scale : 100 * (s.g.nu s.η:ℝ) * s.g.Rpass s.η * (s.g.Kpass+1) = s.η := by
  have hr : (0:ℝ) < s.g.Rpass s.η := zero_lt_one.trans_le s.R_one
  have hk : (0:ℝ) < s.g.Kpass := by exact_mod_cast s.g.Kpass_pos
  simp only [Mesh.nu,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat]
  field_simp

lemma β_eq (hn : 0 < n) :
    10*(s.g.Rpass s.η:ℝ)*s.βsearch n*(n:ℝ)^2 = s.g.nu s.η := by
  have hr : (0:ℝ) < s.g.Rpass s.η := zero_lt_one.trans_le s.R_one
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  unfold βsearch
  field_simp

variable (u : Point (Fin n)) {M : Mat n} {test : Greedy.Sub n → Bool} {le : ℝ → ℝ → Bool}
  {B V : ℝ} {f : Finset (Fin n) → ℝ} (p : Law (Fin n) C Ω)

theorem search_bound (ht : ∀ Y, test Y = true ↔ M.ind Y) (hx : Hull M u.real)
    (hc : ∀ a b, le a b = true ↔ a ≤ b) (hn : 0 < n)
    (hf : Compare.Submodular f) (hnn : ∀ U, 0 ≤ f U) (hu : ∀ U, f U ≤ n*B)
    (hb : 0 < B) (hBV : B ≤ V) (c₀ : C)
    (hd : ∀ o, Disjoint (s.sparseSet u) (p.dense o))
    (hμ : ∀ o, 0 ≤ p.μ o) (hR : ∑ o, p.μ o ≤ s.g.Rpass s.η)
    (hr : ∀ o, 0 ≤ p.r o ∧ p.r o ≤ s.g.nu s.η)
    (hbad : avg p.μ (fun o => bad (s.g.nu s.η) (p.r o) (LocalBound.fraction (p.colors o))) ≤
      (s.g.Rpass s.η:ℝ)*s.βsearch n)
    (hF : ∀ a, s.res u M.ind a.W →
      p.Φ f a ≤ (s.g.Rpass s.η:ℝ)*s.g.Kpass*V) :
    let a := s.search u test (p.Φ f) le B c₀
    (∑ i ∈ s.sparseSet u, (s.M:ℝ)*u.real i*p.P f a i) ≤ p.T f a + (s.η:ℝ)*V/4 := by
  let a := s.search u test (p.Φ f) le B c₀
  have hu' (w : State (Fin n) C) : p.Φ f w ≤ (s.g.Rpass s.η:ℝ)*n*B := by
    refine (mono hμ (fun o => hu (p.Z w o))).trans ?_
    rw [avg,← sum_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right hR (by positivity)
  have h0 : 0 ≤ p.Φ f (start c₀) := nn hμ (fun _ => hnn _)
  have hs : Stable (s.res u M.ind) (p.Φ f) (s.moveThreshold n B) a :=
    s.search_spec u ht hx hc hn hb c₀ h0 (fun w _ => hu' w)
  obtain ⟨N,_,_⟩ := s.residual_of_hull u M ht hx
  obtain ⟨J,hj,hm,_,h₁,h₂⟩ := s.residual_weight u M ht hx (p.P f a)
  have step : (Fintype.card (Fin n):ℝ)*s.moveThreshold n B = (s.g.nu s.η:ℝ)*B := by
    rw [Fintype.card_fin,s.threshold_eq hn]
  exact Law.stable_bound N hs hf hnn (by simpa using hu)
    (fun o => Disjoint.mono_left hs.legal.1 (hd o)) hμ hr hbad (hF a hs.legal)
    s.ν_nonneg s.ν_small s.R_one (by exact_mod_cast s.g.Kpass_pos.le) hb.le hBV
    (step.symm ▸ mul_nonneg s.ν_nonneg hb.le) step.le
    (by rw [Fintype.card_fin,s.β_eq hn]) s.ν_scale.le J hj hm (h₁.trans h₂)

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.search_bound
