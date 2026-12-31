import LocalMoveTop
import LocalMovePrices

/-! Query program for the endpoint correction. The two values for a
prefix difference are taken at the same dense and sparse outcome. -/
namespace Tight.FiniteLP.Stage
open Tight.Exec Tight.LocalMoves Finset
variable {n : ℕ} {A R : Type} [Fintype A] [Encodable A]
    (s : Stage) (u : Point (Fin n)) (d : DenseList s u A)
    (a : State (Fin n) (s.Color n))

def piEntry [Field R] (i : Fin n) : Prog (Fin n) R R :=
  let t := cuts i ∅ (s.ordered u (List.finRange n))
  Prog.diffAll (fun o => s.q * s.topWeight u d o)
    (fun o => s.topSet u d a o ∪ t.2) (fun o => s.topSet u d a o ∪ t.1)

def queryPi [Field R] : Prog (Fin n) R (Fin n → R) :=
  Prog.gather (fun i => s.piEntry u d a i) (List.finRange n)

def piCost (w : Rate) (n t : ℕ) :=
  n * ((t * Fintype.card (Finset (s.Color n))) * (w.value + w.value))

theorem queryPi_pure [Field R] : (s.queryPi u d a : Prog (Fin n) R _).Pure :=
  Prog.Pure.gather (fun _ => Prog.diffAll_pure _ _ _) _

lemma piEntry_safe (E : Env (Fin n) ℝ) (w : Rate) (i : Fin n) :
    (s.piEntry u d a i).Safe E w
      (Fintype.card (s.TopOutcomes n A) * (w.value+w.value)) (· = s.piDet u d E.value a i) := by
  unfold piEntry
  apply (Prog.diffAll_safe E w _ _ _).mono le_rfl
  rintro _ rfl
  simp only [piDet,gains,kDet,topValue,Rat.cast_mul,← mul_sub,sub_sub_sub_cancel_right,
    ← sum_sub_distrib,← mul_sum,mul_assoc]

theorem queryPi_safe (E : Env (Fin n) ℝ) (w : Rate) :
    (s.queryPi u d a).Safe E w (s.piCost w n (Fintype.card A))
      (· = s.piDet u d E.value a) := by
  simpa only [List.length_finRange,piCost,queryPi,TopOutcomes,Fintype.card_prod] using
    Prog.gather_exact (s.piEntry_safe u d a E w) (fun i => List.mem_finRange i)

theorem major_piCost (w : Rate) {t : ℕ → ℕ} (ht : Major t) :
    Major (fun n => s.piCost w n (t n)) :=
  Major.size.mul ((ht.mul s.major_searchColors.2).mul (Major.const _))

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.queryPi_safe
#print axioms Tight.FiniteLP.Stage.queryPi_pure
#print axioms Tight.FiniteLP.Stage.major_piCost
