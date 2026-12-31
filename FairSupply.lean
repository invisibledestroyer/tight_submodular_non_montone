import FairCoupled

/-! Sufficient condition for deterministic polynomial query complexity.
It involves only the test at one bias, 1/2. -/
namespace Tight.Exec.DetOuter
open Tight.FiniteLP Tight.Fair

def FairSupply : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ (A : ℕ → Type) (i : ∀ n, Fintype (A n)),
      letI := i
      ∃ (μ : ∀ n, A n → ℚ) (Z : ∀ n, A n → Finset (Fin n)),
        Major (fun n => Fintype.card (A n)) ∧ ∀ n, Layer (List.finRange n) δ (μ n) (Z n)

theorem dense_of_fair (h : FairSupply) : DenseSupply := by
  intro s
  obtain ⟨k,δ,_,hδ,hd,hb,hc⟩ := s.fair_params
  obtain ⟨A,i,μ,Z,hm,hl⟩ := h δ hδ hd
  letI : ∀ n, Fintype (A n) := i
  refine ⟨fun n => Fin s.levelDen × (Fin k → A n),fun _ => inferInstance,
    fun _ => Encodable.ofCountable _,fun n u => s.fairCoupled u (hl n) hb hd.le hc,
    major_shared s.levelDen k hm,?_⟩
  exact fun n u X _ => s.fairCoupled_assoc u (hl n) hb hd.le hc X

theorem attain_of_fair (h : FairSupply) (ε : ℝ) (he : 0 < ε) :
    Certificate.C - ε ∈ Match.ratios family :=
  attain (implements_of_data (efficient_of_supply (dense_of_fair h))) ε he

theorem common_of_fair (h : FairSupply) :
    IsLUB (Match.ratios family) Certificate.C ∧ IsLUB Hardness.poly Certificate.C :=
  common_of_supply (dense_of_fair h)

end Tight.Exec.DetOuter
#print axioms Tight.Exec.DetOuter.dense_of_fair
#print axioms Tight.Exec.DetOuter.attain_of_fair
#print axioms Tight.Exec.DetOuter.common_of_fair
