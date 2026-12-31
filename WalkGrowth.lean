import WalkTape
import DetGrowth

/-! The only exponential factor in this bound is the size of the explicit
independent dense tape. Every global comparison on a fixed tape has
polynomial cost, including those in pending tight components. -/
namespace Tight.GridRound
open Tight.Exec

lemma pickCost_mul (d t k : ℕ) (w : Rate) :
    pickCost (d*t) k w = d * pickCost t k w := by
  unfold pickCost
  ac_rfl

lemma advanceCost_mul (q n d t k : ℕ) (w : Rate) (hd : 0 < d) :
    advanceCost q n (d*t) k w ≤ d * advanceCost q n t k w := by
  rw [advanceCost,advanceCost,pickCost_mul,Nat.mul_add,Nat.mul_add,Nat.mul_add]
  have hu (x : ℕ) : x ≤ d*x := Nat.le_mul_of_pos_left _ hd
  exact Nat.add_le_add (hu _) (Nat.add_le_add (hu _) (Nat.add_le_add le_rfl (hu _)))

lemma cost_mul (q n d t : ℕ) (w : Rate) (hd : 0 < d) :
    cost q n (d*t) w ≤ d * cost q n t w := by
  unfold cost
  rw [mul_left_comm d]
  exact Nat.mul_le_mul_left _ (advanceCost_mul _ _ _ _ _ _ hd)

end Tight.GridRound

namespace Tight.Exec
open FiniteLP Major DetOuter
variable (s : Stage) {b : ℕ} (w : Rate)

lemma tape_walk_charge (hb : s.levelDen ≤ b) :
    ExpMajor b (s.tapeWalkLimits.charge w) := by
  have h := s.levelDen_pos.trans_le hb
  have ht : ExpMajor b (fun n => Fintype.card (s.Tapes n)) := by
    simp_rw [s.tapes_size]
    exact ExpMajor.power hb
  have hu : ExpMajor b (fun n => Fintype.card (s.Tapes n)*Fintype.card (Finset (s.Color n))) :=
    ht.right s.major_searchColors.2
  have ho := hu.left (const (Fintype.card s.g.Diag))
  have htable : ExpMajor b (fun n => s.tableCost w n (Fintype.card (s.Tapes n))) :=
    ((ExpMajor.lift h (s.major_resCost w)).add
      ((ho.right (const w.value)).add (ho.right (const w.value)))).left
        (s.major_moves s.major_searchColors.1)
  have hprice : ExpMajor b (fun n => s.nodePricesCost n (Fintype.card (s.Tapes n)) w) :=
    ((hu.right (const w.value)).left (size.add (const 1))).left (const _)
  have hdir : ExpMajor b (fun n => s.dirCost w n (Fintype.card (s.Tapes n))) :=
    ((ho.right (const _)).left size).add ((hu.right (const _)).left size)
  have hc : ExpMajor b (fun n => GridRound.cost s.gridDen n
      (Fintype.card (s.Tapes n)*Fintype.card (Finset (s.Color n))) w) := by
    refine ⟨_,GridRound.major_cost s.gridDen w s.major_searchColors.2,?_⟩
    intro n
    dsimp only
    rw [s.tapes_size]
    exact (GridRound.cost_mul _ _ _ _ _ (pow_pos s.levelDen_pos n)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb n))
  have hr := (hc.add (ExpMajor.lift h (const (w.value+w.value)))).left (const s.g.diags.length)
  exact htable.add (hprice.add (hdir.add hr))

end Tight.Exec

namespace Tight.Final
open Tight.FiniteLP Tight.Exec Tight.Exec.DetOuter Tight.Certificate Tight.Greedy
variable {ε : ℚ} (he : 0 < ε)

def walkBase : ℕ :=
  let h := (Search.run_spec he).1
  max 1 (Finset.univ.sup fun j => (h.pass j).levelDen)

theorem walk_growth (w : Rate) :
    ∃ p : Polynomial ℕ, ∀ n, walkBudget he w n ≤ (walkBase he)^n * p.eval n := by
  let h := (Search.run_spec he).1
  have hb : 0 < walkBase he := zero_lt_one.trans_le (le_max_left _ _)
  have hs (j) := tape_walk_charge (h.pass j) w (b := walkBase he)
    ((Finset.le_sup (f := fun i => (h.pass i).levelDen) (Finset.mem_univ j)).trans
      (le_max_right _ _))
  have hc := ExpMajor.sum (fun j => (h.pass j).tapeWalkLimits.charge w) hs
  have hd : ExpMajor (walkBase he) ((total (fun j => (h.pass j).tapeWalkLimits)).charge w) :=
    (hc.add (ExpMajor.lift hb (Major.const (w.value+w.value)))).left (Major.const _)
  obtain ⟨g,⟨p,hp⟩,hg⟩ := outer_charge w (Search.run he).η hb hd
  exact ⟨p,fun n => (hg n).trans (Nat.mul_le_mul_left _ (hp n))⟩

theorem walk_bound (w : Rate) :
    ∃ p : Polynomial ℕ, ∀ n, (preparedWalk he realLE n).Pure ∧
      ∀ (M : Mat n) (E : Env (Fin n) ℝ), Instance M E →
        ∀ O, M.ind O → (∀ U, M.ind U → E.value U ≤ E.value O) →
          (preparedWalk he realLE n).Safe E w ((walkBase he)^n * p.eval n)
            (fun I => M.ind I ∧ (C-(ε:ℝ))*E.value O ≤ E.value I) := by
  obtain ⟨p,h⟩ := walk_growth he w
  refine ⟨p,fun n => ⟨walk_pure he n,?_⟩⟩
  intro M E hi O ho opt
  exact ((prepared_walk he hi O ho opt).2 w).mono (h n) (fun _ => id)
end Tight.Final
#print axioms Tight.GridRound.cost_mul
#print axioms Tight.Exec.tape_walk_charge
#print axioms Tight.Final.walk_growth
#print axioms Tight.Final.walk_bound
