import FairGridLayer
import FairSupply

/-! One-dimensional noise and its integer threshold test suffice for
the whole deterministic result. The intermediate bound controls both
the number of atoms and the common rational denominator. -/
namespace Tight.Fair
open Exec
variable {δ : ℝ} {L K d : ℕ}

theorem major_experiments (g : ∀ n, Experiment δ L K (code d n)) :
    Major (fun n => Fintype.card (g n).Atoms) ∧ Major (fun n => (g n).denom) := by
  have hs : Major (fun n => Fintype.card (g n).Store) :=
    major_threshold d L K (fun n => (g n).H) (fun n => (g n).width)
  have hp : Major (fun n => Fintype.card (g n).Label) := by
    simp only [Experiment.Label,Fintype.card_prod,Fintype.card_bool]
    exact hs.mul (Major.const 2)
  refine ⟨?_,major_robustDen δ hp⟩
  simp only [Experiment.Atoms,Fintype.card_sum,Fintype.card_bool]
  exact hp.add (Major.const 2)

theorem integer_grid (h : IntegerEstimate) (hd : 0 < δ) (hd' : δ < 1) :
    ∃ (A : ℕ → Type) (i : ∀ n, Fintype (A n)) (D : ℕ → ℕ),
      letI := i
      ∃ (v : ∀ n, A n → Fin (D n+1)) (Z : ∀ n, A n → Finset (Fin n)),
        Major (fun n => Fintype.card (A n)) ∧ Major D ∧
        ∀ n, 0 < D n ∧ Layer (List.finRange n) δ (gridMass (D n) (v n)) (Z n) := by
  obtain ⟨ρ,L,K,hρ,hg⟩ := h δ hd hd'
  obtain ⟨d,hpos,_,hover⟩ := exists_code hρ
  let g (n : ℕ) := Classical.choice (hg n _ _ (code d n) (codeLen_pos hpos n) (hover n))
  have hv (n : ℕ) : ∃ v : (g n).Atoms → Fin ((g n).denom+1),
      Layer (List.finRange n) δ (gridMass (g n).denom v) (g n).fieldSet := by
    obtain ⟨p,hp,he⟩ := (g n).layer_grid hd hd'
    obtain ⟨v,hr⟩ := hp.grid (robustDen_pos _ _) he
    exact ⟨v,hr.symm ▸ hp⟩
  choose v hval using hv
  obtain ⟨ha,hm⟩ := major_experiments g
  exact ⟨fun n => (g n).Atoms,fun _ => inferInstance,fun n => (g n).denom,
    v,fun n => (g n).fieldSet,ha,hm,fun n => ⟨robustDen_pos _ _,hval n⟩⟩

end Tight.Fair

namespace Tight.Exec.DetOuter
open Tight.Fair

theorem fair_of_integer (h : IntegerEstimate) : FairSupply := by
  intro δ hd hd'
  obtain ⟨A,i,D,v,Z,hm,_,hl⟩ := integer_grid h hd hd'
  exact ⟨A,i,fun n => gridMass (D n) (v n),Z,hm,fun n => (hl n).2⟩

theorem attain_of_integer (h : IntegerEstimate) (ε : ℝ) (he : 0 < ε) :
    Certificate.C - ε ∈ Match.ratios family :=
  attain_of_fair (fair_of_integer h) ε he

theorem common_of_integer (h : IntegerEstimate) :
    IsLUB (Match.ratios family) Certificate.C ∧ IsLUB Hardness.poly Certificate.C :=
  common_of_fair (fair_of_integer h)

end Tight.Exec.DetOuter
#print axioms Tight.Fair.integer_grid
#print axioms Tight.Exec.DetOuter.attain_of_integer
#print axioms Tight.Exec.DetOuter.common_of_integer
