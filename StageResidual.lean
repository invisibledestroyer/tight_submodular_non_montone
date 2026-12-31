import StageFiber

namespace Tight.FiniteLP.Stage
open Tight.Packing Finset
variable {I : Type} [DecidableEq I] [Fintype I] (s : Stage) (u : Point I)

def res (P : Finset I → Prop) :=
  residual (Can (single Prod.fst P) (Fin s.M)) s.optLabel (s.reserve u) (s.sparseSet u)

noncomputable def scaled (i : I) :=
  if i ∈ s.sparseSet u then (s.M:ℝ)*u.real i else 0

variable [Encodable I]

def edges (I : Type) [Fintype I] [Encodable I] :=
  Encodable.sortedUniv (s.Label I × Fin s.M)

def resTest (test : Finset I → Bool) :=
  residualTest (canTest (singleTest Prod.fst test) (s.edges I))
    s.optLabel (s.reserve u) (s.sparseSet u)

variable {P : Finset I → Prop} {test : Finset I → Bool}
    (M : Independent P) (ht : ∀ Y, test Y = true ↔ P Y) (hx : Fits P u.real)

include M ht in
lemma resTest_spec (A : Finset I) : s.resTest u test A = true ↔ s.res u P A := by
  exact residualTest_spec (canTest_spec (single_matroid Prod.fst M)
    (singleTest_spec Prod.fst ht) (fun z => Encodable.mem_sortedUniv z)) _ _ _ _

include M ht hx

lemma reserve_can :
    Can (single Prod.fst P) (Fin s.M) (s.reserve u) := by
  exact reserved (single_matroid Prod.fst M) (singleTest_spec Prod.fst ht)
    (l := s.edges I) (fun z => Encodable.mem_sortedUniv z)
    (s.reserve_weight u) (s.pool_bound u ht hx)

theorem resIndependent : Independent (s.res u P) := by
  exact residual_matroid (can_matroid (single_matroid Prod.fst M)
    (singleTest_spec Prod.fst ht) (l := s.edges I) (fun z => Encodable.mem_sortedUniv z))
    (s.reserve_can u M ht hx) (s.optional_outside u) _

theorem resFits : Fits (s.res u P) (s.scaled u) := by
  exact residual_fits (single_matroid Prod.fst M) (singleTest_spec Prod.fst ht)
    (l := s.edges I) (fun z => Encodable.mem_sortedUniv z)
    (s.optional_outside u) (s.reserve_weight u) (s.pool_bound u ht hx) (s.optional_le u)

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.resTest_spec
#print axioms Tight.FiniteLP.Stage.resIndependent
#print axioms Tight.FiniteLP.Stage.resFits
