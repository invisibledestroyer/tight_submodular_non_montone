import FairStability

/-! A fixed number of fair layers suffices for every ground size.
δ denotes the relative loss allowed per layer. -/
namespace Tight.Sampling

lemma fair_bernoulli {δ : ℝ} (hd : δ ≤ 1) (k : ℕ) :
    1-(k:ℝ)*δ ≤ (1-δ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hd))
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg δ)]

lemma fair_factor {δ t : ℝ} (hd : 0 ≤ δ ∧ δ ≤ 1) (ht : 0 ≤ t) (k : ℕ) :
    1-(k:ℝ)*δ-2*t ≤ (1-δ)^k * (1-t)^2 := by
  have h₀ := pow_nonneg (sub_nonneg.mpr hd.2) k
  have h₁ := pow_le_one₀ (sub_nonneg.mpr hd.2) (sub_le_self 1 hd.1) (n := k)
  have h₂ := mul_le_mul_of_nonneg_right h₁ ht
  linarith only [fair_bernoulli hd.2 k,h₂,mul_nonneg h₀ (sq_nonneg t)]

theorem fair_parameters {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∃ (k : ℕ) (δ : ℝ), 1 ≤ k ∧ 0 < δ ∧ δ < 1 ∧ (1:ℝ)/2^k ≤ a ∧
      1-ε ≤ (1-δ)^k * (1-(1/2^k)/a)^2 := by
  let e := min ε 1
  have he₀ : 0 < e := lt_min he one_pos
  have he₁ : e ≤ 1 := min_le_right _ _
  have he₂ : e ≤ ε := min_le_left _ _
  have hp : 0 < (e/4)*a := by positivity
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/((e/4)*a)) (show (1:ℝ) < 2 by norm_num)
  let k := m+1
  have hk : 1 ≤ k := Nat.succ_pos _
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0:ℝ) < k := zero_lt_one.trans_le hk'
  have hh : (1:ℝ)/((e/4)*a) ≤ 2^k :=
    hm.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))
  have hq : (1:ℝ)/2^k ≤ (e/4)*a := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hp).mp hh
  have hb : (1:ℝ)/2^k ≤ a :=
    hq.trans (mul_le_of_le_one_left ha.le (by linarith only [he₁]))
  let δ := e/(2*(k:ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1 := (div_lt_one (by positivity : 0 < 2*(k:ℝ))).mpr (by
    linarith only [he₁,hk'])
  have heq : (k:ℝ)*δ = e/2 := by unfold δ; field_simp
  refine ⟨k,δ,hk,hd,hd',hb,?_⟩
  apply le_trans _ (fair_factor ⟨hd.le,hd'.le⟩ (by positivity) k)
  linarith only [heq,he₂,(div_le_iff₀ ha).mpr hq]

end Tight.Sampling

namespace Tight.FiniteLP.Stage
open Tight.Sampling Tight.Compare
variable (s : Stage)

theorem fair_params :
    ∃ (k : ℕ) (δ : ℝ), 1 ≤ k ∧ 0 < δ ∧ δ < 1 ∧ (1:ℝ)/2^k ≤ (s.a:ℝ)/2 ∧
      1-(s.ζ:ℝ) ≤ (1-δ)^k * (1-(1/2^k)/((s.a:ℝ)/2))^2 :=
  fair_parameters (half_pos (by exact_mod_cast s.a_range.1)) (by exact_mod_cast s.ζ_pos)

variable {n k : ℕ} (u : Point (Fin n)) {x y : Fin n → ℝ} {δ : ℝ}
    {l : List (Fin n)} {f : Finset (Fin n) → ℝ}

theorem fair_stable (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (hx : s.nodeAllowed u x) (hy : ProbVec y) (hb : (1:ℝ)/2^k ≤ (s.a:ℝ)/2)
    (hfix : ∀ i, x i = 0 → y i = 0) (hxy : ∀ i, |y i - x i| ≤ 1/2^k)
    (hδ : δ ≤ 1)
    (hcost : 1-(s.ζ:ℝ) ≤ (1-δ)^k * (1-(1/2^k)/((s.a:ℝ)/2))^2) :
    (1-(s.ζ:ℝ))*draw l x f ≤ (1-δ)^k * draw l y f := by
  refine (mul_le_mul_of_nonneg_right hcost (draw_nonneg hn (s.nodeAllowed_prob u hx))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (s.nodeAllowed_near u hl hf hn hx hy hb hfix hxy)
    (pow_nonneg (sub_nonneg.mpr hδ) k)

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.fair_params
#print axioms Tight.FiniteLP.Stage.fair_stable
