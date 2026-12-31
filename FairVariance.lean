import FairIID
import Mathlib.Data.Real.Sqrt

/-! Independent centered perturbations on distinct coordinates.
Only their individual second moments contribute to the squared sum. -/
namespace Tight.Fair
open Finset
variable {X J R : Type} [Fintype X] {p : X → ℝ}

/-- Cauchy–Schwarz for one finite probability distribution. -/
lemma mean_abs_sq_le (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1) (g : X → ℝ) :
    (∑ x, p x * |g x|)^2 ≤ ∑ x, p x * (g x)^2 := by
  let M := ∑ x, p x * |g x|
  have h : 0 ≤ ∑ x, p x * (|g x|-M)^2 :=
    sum_nonneg fun x _ => mul_nonneg (hp x) (sq_nonneg _)
  have he (x : X) : p x * (|g x|-M)^2 =
      p x*(g x)^2 - (p x*|g x|)*(2*M) + p x*M^2 := by
    rw [sub_sq,sq_abs]
    ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← sum_mul,ht,one_mul] at h
  unfold M at h
  linarith only [h]

variable [Fintype J] [DecidableEq J]

lemma iid_cross (ht : ∑ x, p x = 1) {i j : J} (hij : i ≠ j)
    (a b : X → ℝ) (ha : ∑ x, p x * a x = 0) :
    (∑ v : J → X, iidMass p v * (a (v i) * b (v j))) = 0 := by
  rw [iid_resample ht (fun v => a (v i)*b (v j)) i,Fintype.sum_prod_type,sum_comm]
  have hf (x : X) (v : J → X) :
      p x * iidMass p v * (a x * b (v j)) = p x * a x * (iidMass p v * b (v j)) := by ring
  simp only [Function.update_self,Function.update_of_ne hij.symm,hf,← sum_mul,ha,
    zero_mul,sum_const_zero]

variable [Fintype R]

theorem iid_variance (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1)
    (b : R → J) (hb : Function.Injective b) (e : R → X → ℝ)
    (he : ∀ j, ∑ x, p x * e j x = 0) :
    (∑ v : J → X, iidMass p v * (∑ j, e j (v (b j)))^2) =
      ∑ j, ∑ x, p x * (e j x)^2 := by
  classical
  have hs (v : J → X) : (∑ j, e j (v (b j)))^2 =
      ∑ i, ∑ j, e i (v (b i))*e j (v (b j)) := by
    rw [pow_two,sum_mul]
    simp only [mul_sum]
  simp only [hs,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,sum_eq_single i]
  · simp only [pow_two]
    exact iid_test hp ht (fun x => e i x * e i x) (b i)
  · intro j _ hji
    exact iid_cross ht (hb.ne hji.symm) (e i) (e j) (he i)
  simp

theorem iid_abs_sum (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1)
    (b : R → J) (hb : Function.Injective b) (e : R → X → ℝ)
    (he : ∀ j, ∑ x, p x * e j x = 0) {Q : ℝ}
    (hu : ∀ j x, |e j x| ≤ Q) (hQ : 0 ≤ Q) :
    (∑ v : J → X, iidMass p v * |∑ j, e j (v (b j))|) ≤
      Real.sqrt (Fintype.card R) * Q := by
  have hh (j : R) : (∑ x, p x * (e j x)^2) ≤ Q^2 := by
    have hx (x : X) : (e j x)^2 ≤ Q^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu j x) _
    refine (sum_le_sum (s := univ) (fun x _ =>
      mul_le_mul_of_nonneg_left (hx x) (hp x))).trans_eq ?_
    rw [← sum_mul,ht,one_mul]
  have hn : 0 ≤ ∑ v : J → X, iidMass p v * |∑ j, e j (v (b j))| :=
    sum_nonneg (fun v _ => mul_nonneg (iid_nn hp v) (abs_nonneg _))
  rw [← sq_le_sq₀ hn (mul_nonneg (Real.sqrt_nonneg _) hQ),mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  refine (mean_abs_sq_le (iid_nn hp) (iid_total ht) (fun v => ∑ j, e j (v (b j)))).trans ?_
  rw [iid_variance hp ht b hb e he]
  exact (sum_le_sum (s := univ) (fun j _ => hh j)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])

end Tight.Fair
#print axioms Tight.Fair.mean_abs_sq_le
#print axioms Tight.Fair.iid_cross
#print axioms Tight.Fair.iid_variance
#print axioms Tight.Fair.iid_abs_sum
