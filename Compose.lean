import Flatten
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Quantitative chain rule for a scalar cutoff applied to a squared radius.
    The weighted estimates avoid division at points of the diagonal. -/
noncomputable section
namespace Tight.Smoothing
open Hessian Set

variable {I S : Type} [Fintype I] [Fintype S]

def composed {r : Pair I → ℝ} (dr : Along r) (nr : ∀ x, 0 ≤ r x)
    {g p q : ℝ → ℝ} (hp : ∀ t, 0 ≤ t → HasDerivAt g (p t) t)
    (hq : ∀ t, 0 ≤ t → HasDerivAt p (q t) t) : Along (g ∘ r) where
  first x u := p (r x) * dr.first x u
  second x u v := (q (r x) * dr.first x u) * dr.first x v + p (r x) * dr.second x u v
  deriv x u t ht := (hp _ (nr _)).comp t (dr.deriv x u t ht)
  deriv_first x u v t ht :=
    ((hq _ (nr _)).comp t (dr.deriv x u t ht)).mul (dr.deriv_first x u v t ht)

private lemma weighted {x y r ε C : ℝ} (h : |x| * r ≤ ε) (hy : y ≤ C * r) (hc : 0 ≤ C) :
    |x| * y ≤ ε * C := by
  calc
    _ ≤ |x| * (C * r) := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    _ = |x| * r * C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h hc

structure Cut (H : I → Finset S) (K margin : ℝ) where
  θ : Pair I → ℝ
  derivs : Along θ
  ζ : ℝ
  hζ : 0 < ζ
  A : ℝ
  B : ℝ
  range : ∀ x ∈ Icc (0 : Pair I) 1, θ x ∈ Icc (0 : ℝ) 1
  near : ∀ x ∈ Icc (0 : Pair I) 1, (∀ j, |x.1 j - x.2 j| < ζ) → θ x = 0
  far : θ (1,0) = 1
  first : ∀ x ∈ Icc (0 : Pair I) 1, ∀ u, 0 ≤ u →
    |derivs.first x u| * radius H x ≤ A * mass u
  second : ∀ x ∈ Icc (0 : Pair I) 1, ∀ u v, 0 ≤ u → 0 ≤ v →
    |derivs.second x u v| * radius H x ^ 2 ≤ B * mass u * mass v
  room : (2 * A + B) * K ≤ margin

def ScalarStep : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ (g p q : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
    (∀ t, 0 ≤ t → HasDerivAt g (p t) t) ∧
    (∀ t, 0 ≤ t → HasDerivAt p (q t) t) ∧
    (∀ t, 0 ≤ t → 0 ≤ g t ∧ g t ≤ 1) ∧
    (∀ t, 0 ≤ t → t < δ → g t = 0) ∧ (∀ t, 1 ≤ t → g t = 1) ∧
    (∀ t, 0 ≤ t → |p t| * t ≤ ε) ∧ (∀ t, 0 ≤ t → |q t| * t^2 ≤ ε)

theorem cut_exists (step : ScalarStep) (H : I → Finset S)
    {K margin : ℝ} (hK : 0 ≤ K) (hm : 0 < margin)
    {r : Pair I → ℝ} (dr : Along r) (nr : ∀ x, 0 ≤ r x)
    (far : 1 ≤ r (1,0)) (near : ∀ δ : ℝ, 0 < δ →
      ∃ ζ > (0:ℝ), ∀ x, (∀ i, |x.1 i - x.2 i| < ζ) → r x < δ)
    {L : ℝ} (hL : 0 ≤ L)
    (bounds : ∀ x : Pair I, ∀ u v : Pair I, 0 ≤ u → 0 ≤ v →
      |dr.first x u| * radius H x ≤ L * mass u * r x ∧
      |dr.second x u v| * (radius H x)^2 ≤ L * mass u * mass v * r x) :
    Nonempty (Cut H K margin) := by
  let ε := margin / ((3*L + L^2)*K + 1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨g,p,q,δ,hδ,hp,hq,hg,hzero,hone,hfirst,hsecond⟩ := step ε he
  obtain ⟨ζ,hζ,hnear⟩ := near δ hδ
  refine ⟨⟨g ∘ r, composed dr nr hp hq, ζ, hζ, ε*L, ε*(L^2+L),
    fun x _ => hg _ (nr x),fun x _ hx => hzero _ (nr x) (hnear x hx),hone _ far,
    ?_,?_,?_⟩⟩
  · intro x _ u hu
    have h := weighted (hfirst _ (nr x)) (bounds x u u hu hu).1 (mul_nonneg hL (mass_nonneg hu))
    simp only [composed, abs_mul]
    linarith only [h]
  · intro x _ u v hu hv
    have hu0 := mass_nonneg hu
    have hv0 := mass_nonneg hv
    obtain ⟨hx,hy⟩ := bounds x u v hu hv
    have hz := (bounds x v u hv hu).1
    have hr : 0 ≤ radius H x := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hprod : |dr.first x u| * |dr.first x v| * radius H x ^ 2 ≤
        L^2 * mass u * mass v * r x ^ 2 := by
      linarith only [mul_le_mul hx hz (mul_nonneg (abs_nonneg _) hr)
        (mul_nonneg (mul_nonneg hL hu0) (nr x))]
    have h2 := weighted (hsecond _ (nr x)) hprod (by positivity)
    have h1 := weighted (hfirst _ (nr x)) hy (by positivity)
    simp only [composed]
    refine le_trans (mul_le_mul_of_nonneg_right (abs_add_le _ _) (sq_nonneg _)) ?_
    simp only [abs_mul]
    linarith only [h1,h2]
  · have h : ε * ((3*L+L^2)*K + 1) = margin := div_mul_cancel₀ _ (by positivity)
    linarith only [h,he]

end Tight.Smoothing
