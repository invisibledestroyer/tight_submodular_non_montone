import FairIID

/-! Images and pairings of finite product laws. Identities are exact
without positivity or normalization assumptions. -/
namespace Tight.Fair
open Finset
variable {X Y J : Type} [Fintype X]

noncomputable def pushMass [DecidableEq Y] (p : X → ℝ) (g : X → Y) (y : Y) : ℝ :=
  ∑ x, if g x = y then p x else 0

lemma push_nn [DecidableEq Y] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (g : X → Y) (y : Y) :
    0 ≤ pushMass p g y := by
  apply sum_nonneg
  intro x _
  split
  · exact hp x
  exact le_rfl

variable [Fintype Y]

lemma push_total [DecidableEq Y] {p : X → ℝ} (ht : ∑ x, p x = 1) (g : X → Y) :
    ∑ y, pushMass p g y = 1 := by
  unfold pushMass
  rw [sum_comm]
  simpa using ht

theorem push_eval [DecidableEq Y] (p : X → ℝ) (g : X → Y) (f : Y → ℝ) :
    (∑ y, pushMass p g y * f y) = ∑ x, p x * f (g x) := by
  simp only [pushMass,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (g x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  simp

variable [Fintype J] [DecidableEq J]

lemma iid_push_mass [DecidableEq Y] (p : X → ℝ) (g : X → Y) (v : J → Y) :
    iidMass (pushMass p g) v =
      pushMass (iidMass p) (fun w : J → X => fun j => g (w j)) v := by
  change (∏ j, ∑ x, if g x = v j then p x else 0) =
    ∑ w : J → X, if (fun j => g (w j)) = v then iidMass p w else 0
  rw [Fintype.prod_sum (fun j x => if g x = v j then p x else 0)]
  refine sum_congr rfl fun w _ => ?_
  by_cases he : (fun j => g (w j)) = v
  · rw [if_pos he]
    apply prod_congr rfl
    intro j _
    exact if_pos (congrFun he j)
  rw [if_neg he]
  have hn : ¬∀ j, g (w j) = v j := fun h => he (funext h)
  obtain ⟨j,hj⟩ := not_forall.mp hn
  exact prod_eq_zero (mem_univ j) (if_neg hj)

theorem iid_push [DecidableEq Y] (p : X → ℝ) (g : X → Y) (f : (J → Y) → ℝ) :
    (∑ v, iidMass (pushMass p g) v * f v) =
      ∑ w : J → X, iidMass p w * f (fun j => g (w j)) := by
  simp_rw [iid_push_mass]
  exact push_eval (iidMass p) (fun w : J → X => fun j => g (w j)) f

theorem iid_pair (p : X → ℝ) (q : Y → ℝ) (f : (J → X × Y) → ℝ) :
    (∑ w, iidMass (fun z : X × Y => p z.1 * q z.2) w * f w) =
      ∑ x : J → X, iidMass p x * ∑ y : J → Y, iidMass q y * f (fun j => (x j,y j)) := by
  let e : (J → X) × (J → Y) ≃ (J → X × Y) :=
    ⟨fun t j => (t.1 j,t.2 j),fun w => (fun j => (w j).1, fun j => (w j).2),
      fun _ => rfl,fun _ => rfl⟩
  rw [← e.sum_comp (fun w => iidMass (fun z : X × Y => p z.1 * q z.2) w * f w),
    Fintype.sum_prod_type]
  simp only [e,Equiv.coe_fn_mk,iidMass,prod_mul_distrib,mul_sum,mul_assoc]

end Tight.Fair
#print axioms Tight.Fair.push_eval
#print axioms Tight.Fair.iid_push
#print axioms Tight.Fair.iid_pair
