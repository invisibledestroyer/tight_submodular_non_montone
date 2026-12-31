import LocalMoveVector
import StagePrices

namespace Tight.FiniteLP.Stage
open Finset Tight.Exec Tight.LocalMoves Tight.SearchBound
variable {n : ℕ} {A R : Type} [Fintype A] [Encodable A]
    (s : Stage) (u : Point (Fin n)) (d : DenseList s u A)
    (a : State (Fin n) (s.Color n))

/-- Compute the sparse part of the direction using (6.10)'s identity M Pᵢ.
The sampling queries in each pair reuse exactly the same background. -/
def dsEntry [Field R] (i : Fin n) : Prog (Fin n) R R :=
  if i ∈ s.sparseSet u then
    let p := s.table u d
    Prog.diffAll (fun o => (s.M:ℚ)*p.μ o*p.r o)
      (fun o => insert i (p.query a o)) (p.query a)
  else .done 0

def queryDs [Field R] : Prog (Fin n) R (Fin n → R) :=
  Prog.gather (fun i => s.dsEntry u d a i) (List.finRange n)

def dsCost (w : Rate) (n t : ℕ) :=
  n * (s.outcomeCount n t * (w.value + w.value))

theorem queryDs_pure [Field R] : (s.queryDs u d a : Prog (Fin n) R _).Pure := by
  apply Prog.Pure.gather
  intro i
  unfold dsEntry
  split
  · exact Prog.diffAll_pure _ _ _
  exact True.intro

lemma dsEntry_safe (E : Env (Fin n) ℝ) (w : Rate) (i : Fin n) :
    (s.dsEntry u d a i).Safe E w (s.outcomeCount n (Fintype.card A) * (w.value+w.value))
      (· = s.dsDet u d E.value a i) := by
  rw [← s.outcome_count,dsEntry,dsDet]
  split
  · rw [← s.price_eq]
    apply (Prog.diffAll_safe E w _ _ _).mono le_rfl
    rintro _ rfl
    simp only [Law.P,avg,mul_sum,Rat.cast_mul,Rat.cast_natCast,Table.law,
      Table.query,Law.Z,LocalBound.gain,LocalBound.sample,mul_assoc]
  rfl

theorem queryDs_safe (E : Env (Fin n) ℝ) (w : Rate) :
    (s.queryDs u d a).Safe E w (s.dsCost w n (Fintype.card A))
      (· = s.dsDet u d E.value a) := by
  simpa only [List.length_finRange,dsCost,queryDs] using
    Prog.gather_exact (s.dsEntry_safe u d a E w) (fun i => List.mem_finRange i)

theorem major_dsCost (w : Rate) {t : ℕ → ℕ} (ht : Major t) :
    Major (fun n => s.dsCost w n (t n)) :=
  Major.size.mul ((s.major_outcomes ht).mul (Major.const _))

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.queryDs_safe
#print axioms Tight.FiniteLP.Stage.queryDs_pure
#print axioms Tight.FiniteLP.Stage.major_dsCost
