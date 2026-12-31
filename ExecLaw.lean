import ExecTape
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
namespace Tight.Exec
open MeasureTheory MatroidReview.Transcript Finset

def tapeLaw (n : ℕ) : Measure (Tape n) :=
  ((2:ENNReal)^n)⁻¹ • Measure.count

instance tapeProbability (n : ℕ) : IsProbabilityMeasure (tapeLaw n) := by
  constructor
  rw [tapeLaw,Measure.smul_apply,smul_eq_mul,Measure.count_univ,ENat.card_eq_coe_fintype_card,
    tape_card]
  simp
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

lemma tape_integral (n : ℕ) (g : Tape n → ℝ) :
    (∫ w, g w ∂tapeLaw n) = ((2:ℝ)^n)⁻¹ * ∑ w, g w := by
  rw [integral_fintype g Integrable.of_finite,mul_sum]
  apply sum_congr rfl
  intro w _
  simp [measureReal_def,tapeLaw]

variable {I Q : Type} {test : Finset I → Bool} {code : Finset I → Q}
    {f : Q → ℝ} {P : Finset I → Prop} {t : Prog I ℝ (Finset I)} {n : ℕ}

theorem compile_integral (hf : t.Fair) (h : t.Safe ⟨test,f ∘ code⟩ coinRate n P) :
    (∫ w, (run f (compile code test t (List.ofFn w))).2 ∂tapeLaw n) =
      t.mean ⟨test,f ∘ code⟩ (f ∘ code) := by
  rw [tape_integral,compile_sum hf h,inv_mul_cancel_left₀ (by positivity)]

end Tight.Exec
#print axioms Tight.Exec.compile_integral
