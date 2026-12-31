import DetRoundStage

/-! Residual tests use the same deterministic packing oracle as rounding. -/
namespace Tight.FiniteLP.Stage
open Tight.Exec Tight.DetRound
variable {I R : Type} [DecidableEq I] [Fintype I] [Encodable I]
    (s : Stage) (u : Point I)

def resProg (W : Finset I) : Prog I R Bool :=
  (packProg Prod.fst (s.edges I) (s.packedLabels u W)).bind fun z =>
    .done (decide (W ⊆ s.sparseSet u) && decide (z.1 = s.packedLabels u W))

theorem resProg_pure (W : Finset I) : (s.resProg u W (R := R)).Pure :=
  (pack_pure Prod.fst (s.edges I) (s.packedLabels u W)).bind fun _ => True.intro

theorem resProg_exact (E : Env I R) (w : Rate) (W : Finset I) :
    (s.resProg u W).Safe E w (s.packingCost (Fintype.card I) w)
      (· = s.resTest u E.test W) := by
  have h := pack_safe Prod.fst (s.edges I) (s.packedLabels u W) E w
  simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_fin] at h
  exact h.bind (c := 0) (by rintro _ rfl; rfl)

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.resProg_pure
#print axioms Tight.FiniteLP.Stage.resProg_exact
