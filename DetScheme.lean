import DetBundle
import RandomBracket

/-! Pointwise guarantee for a full deterministic execution, with an
explicit request budget. Polynomial growth is a separate conclusion. -/
noncomputable section
namespace Tight.Exec.DetOuter
open Tight.FiniteLP Tight.Certificate Tight.Greedy

structure Implementation where
  limits : Stage → Limits
  code : Stage → Code ℝ
  correct : ∀ s, PassCorrect s (limits s) (code s)

namespace Implementation
variable (p : Implementation) {η : ℚ} {gs : List Mesh} (h : LowerValid η gs)

def combined := total fun j => p.limits (h.pass j)
def algorithm : Policy :=
  finish (full (gs := gs) fun j => p.code (h.pass j)) (p.combined h) η

theorem pure (n : ℕ) : (p.algorithm h n).Pure :=
  run_pure realLE ((correct_of_passes h fun j => p.correct (h.pass j)).pure n) _ _

theorem safe {n : ℕ} {M : Mat n} {E : Env (Fin n) ℝ} (hi : Instance M E)
    {O : Greedy.Sub n} (ho : M.ind O) (opt : ∀ U, M.ind U → E.value U ≤ E.value O)
    (w : Rate) :
    (p.algorithm h n).Safe E w (cost (p.combined h) η w n)
      (fun I => M.ind I ∧ (lowerValue η gs:ℝ)*E.value O ≤ E.value I) := by
  have he : 0 < (η:ℝ) := by exact_mod_cast h.1
  have ha : (FiniteLP.floor gs:ℝ) ≤ 1 := by exact_mod_cast (floor_mem gs).2
  have hc := correct_of_passes h fun j => p.correct (h.pass j)
  apply (run_safe hc h.1 realLE_iff hi ho opt (by linarith only [ha,he]) w).mono le_rfl
  rintro I ⟨hI,hv⟩
  refine ⟨hI,?_⟩
  rw [lowerValue,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,
    max_mul_of_nonneg _ _ (hi.nn O),zero_mul]
  exact max_le (hi.nn _) ((mul_le_mul_of_nonneg_right (by linarith only [he]) (hi.nn O)).trans hv)

variable {ε : ℚ} (he : 0 < ε)
def prepared := p.algorithm (Search.run_spec he).1
def requests := cost (p.combined (Search.run_spec he).1) (Search.run he).η

theorem prepared_safe {n : ℕ} {M : Mat n} {E : Env (Fin n) ℝ} (hi : Instance M E)
    {O : Greedy.Sub n} (ho : M.ind O) (opt : ∀ U, M.ind U → E.value U ≤ E.value O) :
    (p.prepared he n).Pure ∧ ∀ w, (p.prepared he n).Safe E w (p.requests he w n)
      (fun I => M.ind I ∧ (C-(ε:ℝ))*E.value O ≤ E.value I) := by
  have hs := Search.run_spec he
  refine ⟨p.pure hs.1 n,fun w => ?_⟩
  apply (p.safe hs.1 hi ho opt w).mono le_rfl
  rintro I ⟨hI,hv⟩
  exact ⟨hI,(mul_le_mul_of_nonneg_right hs.2.2.2 (hi.nn O)).trans hv⟩

theorem poly_of_charges (hc : ∀ s w, Major ((p.limits s).charge w)) :
    ImplementsPasses :=
  passes_suffice fun s => ⟨p.limits s,p.code s,p.correct s,hc s⟩
end Implementation

/-- A sufficient condition for the polynomial-query conclusion. Only
the dense outcome count and the rounding program's charge remain here. -/
def EfficientData : Prop :=
  ∀ s : Stage, ∃ (A : ℕ → Type) (i : ∀ n, Fintype (A n)) (_ : ∀ n, Encodable (A n)),
    letI := i
    ∃ p : Stage.Data s A, Major (fun n => Fintype.card (A n)) ∧ ∀ w, Major (p.cost w)

theorem implements_of_data (h : EfficientData) : ImplementsPasses := by
  apply passes_suffice
  intro s
  obtain ⟨A,i,e,p,hs,hr⟩ := h s
  exact ⟨p.limits,p.code,p.spec hs hr⟩

theorem common_of_data (h : EfficientData) :
    IsLUB (Match.ratios family) C ∧ IsLUB Hardness.poly C :=
  common (implements_of_data h)

end Tight.Exec.DetOuter
#print axioms Tight.Exec.DetOuter.Implementation.prepared_safe
#print axioms Tight.Exec.DetOuter.common_of_data
