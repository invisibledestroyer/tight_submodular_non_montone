import Main3
import Partition
import RationalHalf
import NumericLimit
import Driver
import Cost

/-! Selected statements in notation close to the manuscript. -/
noncomputable section
namespace Tight
open Certificate Hardness Partition Filter

theorem bracket : Real.exp (-1) ≤ C ∧ C ≤ 1/2 :=
  ⟨C_lower,le_half⟩

/-- Partition capacities, the ground set size, submodularity on ordinary
    finite subsets and the expected-cost claim for all randomized machines. -/
theorem partition_upper {c : ℝ} (hc : C < c) :
    ∃ (I S : Type) (_ : Fintype I) (_ : Nonempty I) (_ : DecidableEq I)
      (_ : Fintype S) (_ : AddGroup S) (_ : DecidableEq S) (H : I → Finset S)
      (f : ∀ m, Query I S m → ℝ) (γ : ℝ), 0 < γ ∧
      ∀ᶠ m : ℕ in atTop,
        (∀ A : Finset (Ground I S m), feasible H (slices A) ↔
          ∀ j, (A.filter fun e => e.1 = j).card ≤ m * (H j).card) ∧
        Submodular.IsSubmodular (f m ∘ slices) ∧
        (∀ A, 0 ≤ f m (slices A)) ∧
        HardAt H (f m) c (Real.exp (γ * (Fintype.card (Ground I S m) : ℝ))) := by
  classical
  obtain ⟨I,S,fi,ni,fs,ad,de,H,f,γ,hγ,h⟩ := upper hc
  refine ⟨I,S,fi,ni,Classical.typeDecidableEq I,fs,ad,de,H,f,γ,hγ,?_⟩
  apply h.mono
  rintro m ⟨hv,hh⟩
  rw [ground_card_real]
  exact ⟨partition_iff H, (valid_on_subsets hv).1, (valid_on_subsets hv).2,hh⟩

/-- A finite, fixed-precision guarantee requiring no grid existence or
    smooth approximation assumption. The two kinds of local data differ. -/
theorem fixed_scheme {p : ℕ} {η α V out : ℝ} (hη : 0 ≤ η) (hV : 0 ≤ V)
    (h : Algorithm.Det p η α V out ∨ Algorithm.Rand p η α V out) :
    (α - 8*η)*V ≤ out := by
  rcases h with h|h
  · exact Match.det_sound hη hV h
  · exact Match.rand_sound hη hV h

/-- The two analytical obligations give one finite list for both versions.
    Any run on the local row data then satisfies the advertised guarantee. -/
theorem prepared_guarantee {State G : Type*} {d : Grid.Scheme State G}
    (grids : Lift.Fine d) (approx : Lift.Approx scores)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (η : ℚ) (gs : List G), 0 < (η:ℝ) ∧ (η:ℝ) < 1/4 ∧
      gs.length = Grid.rounds η ∧ Grid.Good d η (C - η) d.initial gs ∧
      ∀ V out : ℝ, 0 ≤ V →
        (Algorithm.Det gs.length η (C - η) V out ∨
         Algorithm.Rand gs.length η (C - η) V out) → (C - ε)*V ≤ out := by
  obtain ⟨η,gs,hη,hl,_,hn,hg,_,hε⟩ :=
    Grid.prepare C_pos le_one glb (Lift.of_estimates grids approx) he
  exact ⟨η,gs,hη,hl,hn,hg,fun _ _ hv hr =>
    (mul_le_mul_of_nonneg_right hε hv).trans (fixed_scheme hη.le hv hr)⟩

end Tight
#print axioms Tight.partition_upper
#print axioms Tight.Partition.partition_matroid
#print axioms Tight.bracket
#print axioms Tight.fixed_scheme
#print axioms Tight.prepared_guarantee
#print axioms Tight.Cost.Calls.value_queries
#print axioms Tight.Cost.cap_failure
