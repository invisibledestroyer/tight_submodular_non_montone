import DetGrowth
import DetRoundWidth
import DetRoundResidual

/-! Entry points for the finite deterministic implementation and the
separate, conditional polynomial-query result. -/
namespace Tight.FiniteLP.Stage
open Finset

theorem tapes_lower (s : Stage) (n : ℕ) : 2^n ≤ Fintype.card (s.Tapes n) := by
  have hd : (s.nodeLevel 0 false).den ∣ s.levelDen :=
    dvd_prod_of_mem (fun j : Fin (s.g.m+1) × Bool => (s.nodeLevel j.1 j.2).den)
      (mem_univ (0,false))
  obtain ⟨hl,hu⟩ := s.nodeLevel_range 0 false
  obtain ⟨k,hk,hk',_⟩ := Certificate.count_of_ratio (s.nodeLevel 0 false)
    (by linarith only [hl,s.a_range.1]) (by linarith only [hu,s.a_range.1]) s.levelDen_pos hd
  rw [s.tapes_size]
  exact Nat.pow_le_pow_left (by omega) n
end Tight.FiniteLP.Stage

namespace Tight.Final
open Tight.Exec Tight.Greedy Tight.Certificate

/-- Worst-case query bound for the actual deterministic program.
The rational tolerance, comparison oracle and request rate are fixed
before n. The polynomial is uniform over all admissible instances. -/
theorem det_finite_bound {ε : ℚ} (he : 0 < ε) (w : Rate) :
    ∃ p : Polynomial ℕ, ∀ n, (preparedDetFinite he realLE n).Pure ∧
      ∀ (M : Mat n) (E : Env (Fin n) ℝ), Instance M E →
        ∀ O, M.ind O → (∀ U, M.ind U → E.value U ≤ E.value O) →
          (preparedDetFinite he realLE n).Safe E w ((tapeBase he)^n * p.eval n)
            (fun I => M.ind I ∧ (C-(ε:ℝ))*E.value O ≤ E.value I) := by
  obtain ⟨p,h⟩ := finite_growth he w
  refine ⟨p,fun n => ⟨finite_pure he n,?_⟩⟩
  intro M E hi O ho opt
  exact ((prepared_det_finite he hi O ho opt).2 w).mono (h n) (fun _ => id)

end Tight.Final

#check Tight.Final.det_finite_attain
#check Tight.Final.deterministicSet_spec
#check Tight.Final.det_finite_bound
#check Tight.Exec.DetOuter.common_of_data
#print axioms Tight.FiniteLP.Stage.selectSparse_signed
#print axioms Tight.FiniteLP.Stage.det_normal
#print axioms Tight.FiniteLP.Stage.compare_pass
#print axioms Tight.FiniteLP.Stage.resProg_exact
#print axioms Tight.FiniteLP.Stage.bestDiag_safe_all
#print axioms Tight.FiniteLP.Stage.tapes_lower
#print axioms Tight.DetRound.Width.full_width
#print axioms Tight.Final.deterministicSet_spec
#print axioms Tight.Final.det_finite_attain
#print axioms Tight.Final.det_finite_bound
#print axioms Tight.Exec.DetOuter.common_of_data
#print axioms Tight.Final.rand_common
#print axioms Tight.partition_upper
