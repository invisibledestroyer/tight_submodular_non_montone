import ExecRealize

noncomputable section
namespace Tight.Exec
open Tight.Hardness Tight.Greedy Tight.Partition
variable {t : Policy} {c : ℝ}

/-- Transfer a uniform worst-case bound for a fair program to the
expected-query public-partition model, with an oracle-independent tape law. -/
theorem policy_poly (hc : ∀ V u, (V,u) ∈ profile t → c * V ≤ u)
    (b d : ℕ → ℕ) (p : Polynomial ℝ)
    (hfair : ∀ n, (t n).Fair)
    (hcoin : ∀ n (M : Mat n) E, Instance M E → (t n).Safe E coinRate (d n) M.ind)
    (hval : ∀ n (M : Mat n) E, Instance M E → (t n).Safe E valueRate (b n) M.ind)
    (hb : ∀ n : ℕ, 0 < n → (b n:ℝ) ≤ p.eval (n:ℝ)) :
    c ∈ Hardness.poly := by
  classical
  refine ⟨p,?_⟩
  intro I S fi ni fs ag de H
  let n := fun m => Fintype.card (Ground I S m)
  let e := fun m => (Fintype.equivFin (Ground I S m)).symm
  refine ⟨fun m => work (e m) H t (d (n m)),?_,?_⟩
  · intro m _
    exact realizes (e m) H t _ hc (hfair _) (hcoin _ _) (hval _ _)
  intro m hm f hf
  have hn : 0 < n m := by
    rw [show n m = _ from ground_card I S m]
    exact Nat.mul_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos) hm
  rw [← ground_card_real I S m]
  exact (work_le (e m) H t (d (n m)) (hval _ _) hf).trans (hb _ hn)

end Tight.Exec
#print axioms Tight.Exec.policy_poly
