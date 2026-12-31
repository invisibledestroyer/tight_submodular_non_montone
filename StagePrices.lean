import StageLaw
import LocalBoundCurve

/-! Identification of the two integrals in the search with the
    marginal price vector and the derivative of G. -/
noncomputable section
namespace Tight.FiniteLP.Stage
open Tight.Sampling Tight.SearchBound Tight.LocalMoves Finset
variable {n : ℕ} {A : Type} [Fintype A] (s : Stage) (u : Point (Fin n))
    (d : DenseList s u A) (f : Finset (Fin n) → ℝ) (a : State (Fin n) (s.Color n))

def mDet (X : s.g.Diag) (i : Fin n) : ℝ :=
  ∑ j, (d.prob X j:ℝ) * ∑ O, (s.openMass X O:ℝ) *
    LocalBound.gain f (LocalBound.sample (d.set X j) a.W a.c O) i

def dsDet (i : Fin n) : ℝ :=
  if i ∈ s.sparseSet u then (s.q:ℝ) * ∑ X, s.g.weights.sparse X * s.mDet u d f a X i else 0

def colorPayoff (X : s.g.Diag) :=
  LocalBound.law f (fun j => (d.prob X j:ℝ)) (d.set X) a.W a.c

def along (X : s.g.Diag) :=
  LocalBound.curve (s.colorList n) s.η s.q s.M (s.colorPayoff u d f a X)

def sbDet (X : s.g.Diag) := deriv (s.along u d f a X) (Mesh.coordQ X.val none)

lemma weight_cancel (X : s.g.Diag) :
    (s.potentialWeight X:ℝ)*s.colorProb X * s.M = s.q * s.g.weights.sparse X := by
  have ht : (s.colorTime X:ℝ) ≠ 0 := (show 0 < (s.colorTime X:ℝ) by
    exact_mod_cast s.time_pos X).ne'
  have hm : (s.M:ℝ) ≠ 0 := by exact_mod_cast s.M_pos.ne'
  rw [s.weight_eq,colorProb,Rat.cast_div,Rat.cast_natCast]
  field_simp

lemma price_eq (i : Fin n) :
    (s.M:ℝ) * (s.table u d).law.P f a i =
    (s.q:ℝ) * ∑ X, s.g.weights.sparse X * s.mDet u d f a X i := by
  unfold Law.P
  rw [s.table_sum]
  simp only [mDet,Law.Z,Table.law,table,mul_sum]
  apply sum_congr rfl
  intro X _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro O _
  have h := s.weight_cancel X
  linear_combination (d.prob X j:ℝ) * (s.openMass X O:ℝ) *
    LocalBound.gain f (LocalBound.sample (d.set X j) a.W a.c O) i * h

lemma price_pairing :
    (∑ i, s.dsDet u d f a i * u.real i) =
    ∑ i ∈ s.sparseSet u, (s.M:ℝ)*u.real i*(s.table u d).law.P f a i := by
  simp only [dsDet,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  apply sum_congr rfl
  intro i _
  rw [← s.price_eq]
  ring

lemma slope_eq (X : s.g.Diag) :
    s.sbDet u d f a X =
      ((s.q:ℝ)/s.M) * ∑ k, partialValue (s.colorList n) (s.colorPayoff u d f a X)
        (fun _ => s.colorProb X) k := by
  unfold sbDet along LocalBound.curve
  rw [(LocalBound.draw_slope (s.fullColors n) _ _ _ _ _).deriv]
  simp only [colorProb,colorTime,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]

lemma close_payoff (X : s.g.Diag) :
    (∑ j, (d.prob X j:ℝ) * ∑ O, (s.openMass X O:ℝ) *
      ∑ k : s.Color n, (LocalBound.payoff f (d.set X j) a.W a.c O -
        LocalBound.payoff f (d.set X j) a.W a.c (O.erase k))) =
    (s.colorProb X:ℝ) * ∑ k, partialValue (s.colorList n) (s.colorPayoff u d f a X)
      (fun _ => s.colorProb X) k := by
  rw [← LocalBound.close_avg (s.fullColors n)]
  simp only [s.mass_eq,colorPayoff,LocalBound.law,← sum_sub_distrib,← mul_sub]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro O _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  ring

lemma total_slope :
    (s.table u d).law.T f a = ∑ X, s.g.weights.sparse X * s.sbDet u d f a X := by
  unfold Law.T
  rw [s.table_sum]
  apply sum_congr rfl
  intro X _
  let h := ∑ k, partialValue (s.colorList n) (s.colorPayoff u d f a X)
      (fun _ => s.colorProb X) k
  refine (congrArg ((s.potentialWeight X:ℝ) * ·) (s.close_payoff u d f a X)).trans ?_
  rw [s.slope_eq]
  change (s.potentialWeight X:ℝ) * ((s.colorProb X:ℝ) * h) =
    _ * (((s.q:ℝ)/s.M) * h)
  rw [← mul_assoc,← mul_assoc]
  congr 1
  rw [← mul_div_assoc,eq_div_iff (show (s.M:ℝ) ≠ 0 by exact_mod_cast s.M_pos.ne'),
    s.weight_cancel,mul_comm]

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.price_pairing
#print axioms Tight.FiniteLP.Stage.total_slope
