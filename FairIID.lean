import DetRoundLaw
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite products of a common probability law. Exchanging one input
coordinate with a fresh draw leaves the product distribution unchanged. -/
noncomputable section
namespace Tight.Fair
open Finset DetRound
variable {J X : Type} [Fintype J]

def iidMass (p : X → ℝ) (v : J → X) := ∏ j, p (v j)

lemma iid_nn {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (v : J → X) : 0 ≤ iidMass p v :=
  prod_nonneg (fun _ _ => hp _)

variable [DecidableEq J] [Fintype X] {p : X → ℝ}

theorem iid_total (ht : ∑ x, p x = 1) : ∑ v : J → X, iidMass p v = 1 := by
  unfold iidMass
  rw [← Fintype.prod_sum (fun _ : J => p)]
  simp [ht]

private def trade (j : J) : Equiv.Perm (X × (J → X)) :=
  let e : X × (J → X) → X × (J → X) := fun u => (u.2 j,Function.update u.2 j u.1)
  have he : Function.Involutive e := by
    rintro ⟨x,v⟩
    simp [e]
  ⟨e,e,he,he⟩

omit [Fintype X] in
lemma iid_swap (j : J) (x : X) (v : J → X) :
    p x * iidMass p v = p (v j) * iidMass p (Function.update v j x) := by
  have h : (∏ i ∈ univ.erase j, p (Function.update v j x i)) =
      ∏ i ∈ univ.erase j, p (v i) := by
    exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
  unfold iidMass
  rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase _ (fun i => p
    (Function.update v j x i)) (mem_univ j),h,Function.update_self,mul_left_comm]

theorem iid_resample (ht : ∑ x, p x = 1) (g : (J → X) → ℝ) (j : J) :
    (∑ v, iidMass p v * g v) = ∑ u : X × (J → X),
      p u.1 * iidMass p u.2 * g (Function.update u.2 j u.1) := by
  calc
    _ = ∑ u : X × (J → X), p u.1 * iidMass p u.2 * g u.2 := by
      simp only [Fintype.sum_prod_type,mul_assoc,← mul_sum,← sum_mul,ht,one_mul]
    _ = _ := by
      apply Fintype.sum_equiv (trade j)
      rintro ⟨x,v⟩
      simp only [trade,Equiv.coe_fn_mk,Function.update_idem,Function.update_eq_self]
      rw [iid_swap j x v]

theorem iid_test (_hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1) (g : X → ℝ) (j : J) :
    (∑ v, iidMass p v * g (v j)) = ∑ x, p x * g x := by
  rw [iid_resample ht (fun v => g (v j)) j,Fintype.sum_prod_type]
  simp only [Function.update_self,← sum_mul,← mul_sum,iid_total ht,mul_one]

theorem iid_assoc [LinearOrder X] (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1) :
    AssociatedAt (iidMass (J := J) p) id := by
  have hx : Nonempty X := by
    by_contra! h
    simp at ht
  obtain ⟨x⟩ := hx
  let Z := fun (S : Finset J) (v : J → X) (j : J) => if j ∈ S then v j else x
  have hall (S : Finset J) : AssociatedAt (iidMass (J := J) p) (Z S) := by
    induction S using Finset.induction_on with
    | empty =>
      intro a b _ _
      simp only [Z,notMem_empty,↓reduceIte,← sum_mul,iid_total ht,one_mul,le_refl]
    | @insert j S _ ih =>
      let put := fun u : X × (J → X) => Function.update u.2 j u.1
      have hput : Monotone put := by
        intro a b h i
        by_cases he : i = j
        · simpa [put,he] using h.1
        simp only [put,Function.update_of_ne he]
        exact h.2 i
      have hm := ((ordered hp ht).prod ih hp (iid_nn hp)).map hput
      have he (t : X) (v : J → X) :
          Z (insert j S) (Function.update v j t) = put (t,Z S v) := by
        funext i
        by_cases hi : i = j <;> simp [Z,put,hi]
      intro a b ha hb
      rw [iid_resample ht (fun v => a (Z (insert j S) v) * b (Z (insert j S) v)) j,
        iid_resample ht (fun v => a (Z (insert j S) v)) j,
        iid_resample ht (fun v => b (Z (insert j S) v)) j]
      simp only [he]
      exact hm a b ha hb
  have hz : Z univ = id := by funext v j; simp [Z]
  rw [← hz]
  exact hall _

end Tight.Fair
#print axioms Tight.Fair.iid_total
#print axioms Tight.Fair.iid_resample
#print axioms Tight.Fair.iid_test
#print axioms Tight.Fair.iid_assoc
