import FairRobust

/-! Quantitative slack from the two endpoint atoms. The two observables
are shifted by their minima. There is no division by their oscillations,
so the proof also covers constant observables. -/
namespace Tight.Fair.Robust
open Finset
variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {β e F G a b : ℝ}

lemma shifted_product (hb : 0 < β) (hb' : β < 1)
    (he : 0 ≤ e) (he' : e ≤ β^2/16)
    (ha : 0 ≤ a ∧ a ≤ F) (hc : 0 ≤ b ∧ b ≤ G) :
    (1-β)*(a*b) ≤
      ((1-β)*a + (β-e)*F/2)*((1-β)*b + (β-e)*G/2) := by
  have ht : β/2 ≤ β-e := by
    linarith only [hb,he',mul_le_of_le_one_right hb.le hb'.le]
  have ht' : 0 ≤ β-e := le_trans (by positivity) ht
  have he₂ : e ≤ (β-e)^2/4 := by
    linarith only [he',pow_le_pow_left₀ (by positivity : 0 ≤ β/2) ht 2]
  have hF := ha.1.trans ha.2
  have hG := hc.1.trans hc.2
  have hfg : (1-β)*(a*b) ≤ F*G :=
    (mul_le_of_le_one_left (mul_nonneg ha.1 hc.1) (sub_le_self _ hb.le)).trans
      (mul_le_mul ha.2 hc.2 hc.1 hF)
  have htail := (mul_le_mul_of_nonneg_left hfg he).trans
    (mul_le_mul_of_nonneg_right he₂ (mul_nonneg hF hG))
  have hx := add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) hc.1)
    (mul_nonneg (sub_nonneg.mpr hc.2) ha.1)
  have hy := mul_nonneg (mul_nonneg (sub_nonneg.mpr hb'.le) ht') hx
  linarith only [hy,htail]

lemma mean_range (hm : ∀ o, 0 ≤ μ o) (ht : ∑ o, μ o = 1)
    {f : Ω → ℝ} (hf : ∀ o, 0 ≤ f o ∧ f o ≤ F) :
    0 ≤ ∑ o, μ o*f o ∧ (∑ o, μ o*f o) ≤ F := by
  refine ⟨sum_nonneg fun o _ => mul_nonneg (hm o) (hf o).1,?_⟩
  have h := sum_le_sum (s := univ) fun o _ => mul_le_mul_of_nonneg_left (hf o).2 (hm o)
  rwa [← sum_mul,ht,one_mul] at h

lemma missing (ht : ∑ o, μ o = 1) (q : Ω → ℚ) (β : ℝ) :
    (∑ o, ((1-β)*μ o-(q o:ℝ))) = (1-β) - ∑ o, (q o:ℝ) := by
  rw [sum_sub_distrib,← mul_sum,ht,mul_one]

lemma mean_lower {q : Ω → ℚ} (hu : ∀ o, (q o:ℝ) ≤ (1-β)*μ o)
    (ht : ∑ o, μ o = 1) {f : Ω → ℝ} (hf : ∀ o, f o ≤ F) :
    let e := ∑ o, ((1-β)*μ o-(q o:ℝ))
    (1-β)*(∑ o, μ o*f o) + (β-e)*F/2 ≤
      (∑ o, (q o:ℝ)*f o) + (1 - ∑ o, (q o:ℝ))/2 * F := by
  intro e
  have h : (1-β)*(∑ o, μ o*f o) - (∑ o, (q o:ℝ)*f o) ≤ e*F := by
    unfold e
    rw [mul_sum,← sum_sub_distrib,sum_mul]
    apply sum_le_sum
    intro o _
    rw [← mul_assoc,← sub_mul]
    exact mul_le_mul_of_nonneg_left (hf o) (sub_nonneg.mpr (hu o))
  have he : e = (1-β) - ∑ o, (q o:ℝ) := missing ht q β
  rw [he] at h ⊢
  linarith only [h]

lemma unshift (ht : ∑ o, μ o = 1) (a b : Ω → ℝ) (u v : ℝ)
    (h : (∑ o, μ o * ((a o-u)*(b o-v))) ≤
      (∑ o, μ o * (a o-u))*(∑ o, μ o * (b o-v))) :
    (∑ o, μ o * (a o*b o)) ≤ (∑ o, μ o*a o)*(∑ o, μ o*b o) := by
  have hh (f : Ω → ℝ) (r : ℝ) :
      (∑ o, μ o*(f o-r)) = (∑ o, μ o*f o)-r := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,ht,one_mul]
  have hprod : (∑ o, μ o*((a o-u)*(b o-v))) =
      (∑ o, μ o*(a o*b o))-(∑ o, μ o*a o)*v-(∑ o, μ o*b o)*u+u*v := by
    calc
      _ = ∑ o, (μ o*(a o*b o) - μ o*a o*v - μ o*b o*u + μ o*(u*v)) :=
        sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
          ← sum_mul,← sum_mul,← sum_mul,ht,one_mul]
  rw [hprod,hh a u,hh b v] at h
  linarith only [h]

end Tight.Fair.Robust
#print axioms Tight.Fair.Robust.shifted_product
#print axioms Tight.Fair.Robust.mean_lower
#print axioms Tight.Fair.Robust.unshift
