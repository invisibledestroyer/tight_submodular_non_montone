import RandomFamily
import CertSearch

namespace Tight.Final
open Tight.Exec Tight.FiniteLP Tight.Certificate
variable {ε : ℚ}

/-- Computational part: apply the returned grid data directly. The type R
and comparison are supplied by the exact arithmetic model. -/
def preparedRandom (he : 0 < ε) {R : Type} [Field R] (cmp : R → R → Bool) (n : ℕ) :=
  random (Search.run_spec he).1 cmp n

theorem enclosure (he : 0 < ε) :
    let a := Search.run he
    Search.trial ε (Search.stage he) = some a ∧
    (∀ j < Search.stage he, Search.trial ε j = none) ∧
    LowerValid a.η a.grids ∧ (a.lower:ℝ) ≤ C ∧ C ≤ a.upper ∧ a.upper - a.lower ≤ ε ∧
    (a.lower:ℝ) ∈ Match.ratios randFamily := by
  have hs := Search.run_spec he
  exact ⟨Search.run_eq he,fun _ hj => Search.first_success he hj,hs.1,lower_le hs.1,
    hs.2.1,hs.2.2.1,rand_at hs.1 le_rfl⟩

theorem prepared_random (he : 0 < ε) {n : ℕ} {M : Greedy.Mat n}
    {E : Env (Fin n) ℝ} (hi : Instance M E)
    (O : Finset (Fin n)) (ho : M.ind O) (opt : ∀ U, M.ind U → E.value U ≤ E.value O) :
    let t := preparedRandom he realLE n
    let h := (Search.run_spec he).1
    t.Fair ∧ (∀ w, t.Safe E w (idealCost h (w.charge (depth h n)) n) M.ind) ∧
    ((Search.run he).lower:ℝ)*E.value O ≤ t.mean E E.value ∧
    (0 < n → ∃ b, t.Safe E valueRate b M.ind ∧ (b:ℝ) ≤ (valFactor h:ℝ)*n^5) := by
  let h := (Search.run_spec he).1
  exact ⟨fair h _,random_safe h hi.tested realLE_iff hi.sub hi.nn,
    random_lower h hi.tested realLE_iff hi.sub hi.nn O ho opt,
    random_calls h hi.tested realLE_iff hi.sub hi.nn⟩

end Tight.Final
#print axioms Tight.Final.enclosure
#print axioms Tight.Final.prepared_random
