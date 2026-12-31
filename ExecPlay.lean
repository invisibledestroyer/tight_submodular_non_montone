import ExecVector
import ExecProject
import ExecCompete

namespace Tight.Exec
open Tight.FiniteLP Tight.Packing Tight.Sampling Tight.Greedy Tight.Outer
variable {η : ℚ} {gs : List Mesh} (h : LowerValid η gs) {n : ℕ}
    {R : Type} (le : R → R → Bool) (l : List (Fin n))

/-- Raw program states carry lists of positive atoms. This total conversion
agrees with their marginals on every reachable state. -/
def point (L : Mixture (Fin n)) : Point (Fin n) where
  x i := min 1 (max 0 (coord L i))
  lo _ := le_min zero_le_one (le_max_left _ _)
  hi _ := min_le_left _ _

def choose (L : Mixture (Fin n)) : Prog (Fin n) R (Finset (Fin n)) :=
  Exec.select le (rounding l L) (h.lists (point L))

section Source
variable [Field R] (s : ℕ) (K : R)

def advance (L : Mixture (Fin n)) :=
  (h.sampleDir (point L) l).bind fun d => projectRun le l s L (fun i => d i / K)

def play : ℕ → Mixture (Fin n) → Prog (Fin n) R (Finset (Fin n))
  | 0, _ => .done ∅
  | k+1, L => compete le (choose h le l L) ((advance h le l s K L).bind (play k))

end Source

structure Reach (M : Mat n) (L : Mixture (Fin n)) : Prop where
  valid : Valid M.ind L
  unit : total L = 1
  hull : Hull M (vector L)

variable {L : Mixture (Fin n)} {M : Mat n}
lemma as_point (m : Combo M.ind) : point m.items = m.point := by
  have he : (point m.items).x = m.point.x := by
    funext i
    exact (congrArg (min (1:ℚ)) (max_eq_right (m.point.lo i))).trans (min_eq_right (m.point.hi i))
  have ext : ∀ p q : Point (Fin n), p.x = q.x → p = q := by
    rintro ⟨x,_,_⟩ ⟨y,_,_⟩ hxy
    cases hxy
    rfl
  exact ext _ _ he

lemma point_eq (v : Reach M L) : (point L).real = vector L := by
  funext e
  change ((min 1 (max 0 (coord L e)):ℚ):ℝ) = (coord L e:ℝ)
  rw [max_eq_right (v.valid.cube e).1,min_eq_right ((v.valid.cube e).2.trans_eq v.unit)]

variable {E : Env (Fin n) ℝ} {cmp : ℝ → ℝ → Bool}
    (ht : ∀ U, E.test U = true ↔ M.ind U) (hl : Full l)
    (hf : Compare.Submodular E.value)
include ht hl hf

lemma choose_safe (w : Rate) (v : Reach M L) :
    (choose h cmp l L).Safe E w (h.candidateCost w l.length L.length) M.ind := by
  let m : Combo M.ind := ⟨L,v.valid,v.unit⟩
  unfold choose
  rw [show point L = m.point from as_point m]
  exact h.candidate_safe cmp (ofMat M) ht hl hf m w

lemma choose_mean (hc : ∀ x y, cmp x y = true ↔ x ≤ y) (hn : ∀ U, 0 ≤ E.value U)
    (O : Finset (Fin n)) (opt : ∀ A, M.ind A → E.value A ≤ E.value O)
    (v : Reach M L) :
    ((FiniteLP.floor gs:ℝ)-3*η)*E.value O ≤ (choose h cmp l L).mean E E.value +
      gap (h.direction (point L) l E.value) (Greedy.vertex O) (vector L) := by
  let m : Combo M.ind := ⟨L,v.valid,v.unit⟩
  unfold choose
  rw [show point L = m.point from as_point m]
  exact h.candidate_mean cmp (ofMat M) ht hl hf m hn (fun _ _ => hc _ _) O opt

end Tight.Exec
#print axioms Tight.Exec.choose_mean
