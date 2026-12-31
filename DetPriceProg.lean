import DetPrice
import DetOuterPass

namespace Tight.FiniteLP.Stage
open Tight.Greedy Tight.Exec Tight.LocalMoves Tight.Exec.DetOuter
variable {n : ℕ} {A R : Type} [Fintype A] (s : Stage) (u : Point (Fin n))
    (d : DenseList s u A) (a : State (Fin n) (s.Color n))

/-- Combine a computed table of dense gradients with the sparse
prices and the top correction, reusing them for all coordinates. -/
def assembleDir [Field R] (g : s.g.Dense → Fin n → R) (v z : Fin n → R)
    (i : Fin n) : R :=
  (∑ j : s.g.Dense, ((s.g.p j.2 / u.x i * s.dWeight j : ℚ):R) * g j i)
    + v i + (s.pWeight:R) * z i

lemma assembleDir_eq (f : Greedy.Sub n → ℝ) (g : s.g.Dense → Fin n → ℝ) :
    s.assembleDir u g (s.dsDet u d f a) (s.piDet u d f a) = s.dirDet u d f a g := by
  funext i
  simp only [assembleDir,dirDet,Point.real,dWeight,pWeight,Rat.cast_mul,Rat.cast_div,
    Mesh.weights,Rat.cast_sub,Rat.cast_neg,neg_mul,← sub_eq_add_neg]

variable [Encodable A]

def queryDir [Field R] (g : s.g.Dense → Fin n → R) : Prog (Fin n) R (Fin n → R) :=
  (s.queryDs u d a).bind fun v =>
    (s.queryPi u d a).bind fun z => .done (s.assembleDir u g v z)

def dirCost (w : Rate) (n t : ℕ) := s.dsCost w n t + s.piCost w n t

theorem queryDir_pure [Field R] (g : s.g.Dense → Fin n → R) :
    (s.queryDir u d a g).Pure :=
  (s.queryDs_pure u d a).bind fun _ => (s.queryPi_pure u d a).bind fun _ => True.intro

theorem queryDir_safe (g : s.g.Dense → Fin n → ℝ) (E : Env (Fin n) ℝ) (w : Rate) :
    (s.queryDir u d a g).Safe E w (s.dirCost w n (Fintype.card A))
      (· = s.dirDet u d E.value a g) := by
  apply (s.queryDs_safe u d a E w).bind
  rintro _ rfl
  apply (s.queryPi_safe u d a E w).bind (c := 0)
  rintro _ rfl
  exact s.assembleDir_eq u d a E.value g

theorem major_dirCost (w : Rate) {t : ℕ → ℕ} (ht : Major t) :
    Major (fun n => s.dirCost w n (t n)) :=
  (s.major_dsCost w ht).add (s.major_piCost w ht)

variable {M : Mat n} {E : Env (Fin n) ℝ} {O I : Greedy.Sub n}
    {le : ℝ → ℝ → Bool} {B V : ℝ} (hi : Instance M E)
    (ho : ∀ U, M.ind U → E.value U ≤ E.value O)
    (hb : 0 < B) (hu : ∀ U, E.value U ≤ n*B)

include hi ho hb hu in
theorem selectSparse_safe (hx : Hull M u.real) (hc : ∀ x y, le x y = true ↔ x ≤ y)
    (hn : 0 < n) (hB : B ≤ E.value O) (w : Rate) :
    (s.selectSparse u d le B).Safe E w (s.tableCost w n (Fintype.card A))
      (s.SparseGood u d M E.value (E.value O)) := by
  rw [← s.tableCost_eq]
  apply (s.querySearch_exact u (s.table u d) E le B (s.firstColor n) w).mono le_rfl
  rintro _ rfl
  exact s.terminal_good u d hi.tested hx hc hn hi.sub hi.nn hu hb hB ho

omit [Encodable A] in
include hi ho hb hu in
theorem passResult_of_fixed (g : s.g.Dense → Fin n → ℝ)
    (y : Greedy.Sub n → s.g.Var → ℝ) (hO : M.ind O)
    (hs : s.SparseGood u d M E.value (E.value O) a)
    (h : s.FixedRows u d E.value a g y (E.value O) V)
    (hg : ∀ j i, |g j i| ≤ 2*n*B/s.γ) (hI : M.ind I) (hv : V ≤ E.value I) :
    PassResult s M E O ((s.D:ℝ)*(n:ℝ)^2*B) u (I,s.dirDet u d E.value a g) := by
  refine ⟨hI,s.dirDet_size u d E.value a g hb (fun X => ⟨hi.nn X,hu X⟩) h.support hg,?_⟩
  exact (s.pass_of_fixed u d E.value a g y O hi.tested hi.sub hi.nn ho hO hs h).trans
    (add_le_add_left (add_le_add_left hv _) _)

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.queryDir_safe
#print axioms Tight.FiniteLP.Stage.queryDir_pure
#print axioms Tight.FiniteLP.Stage.major_dirCost
#print axioms Tight.FiniteLP.Stage.selectSparse_safe
#print axioms Tight.FiniteLP.Stage.passResult_of_fixed
