import ExecSum
import ExecCandidate

namespace Tight.FiniteLP.Stage
open Tight.Exec Tight.Sampling Tight.Compare
variable {I R : Type} [DecidableEq I] (s : Stage) (u : Point I) (l : List I) (e : I)

def probQ (X : s.g.Diag) (i : I) := s.y X (u.x i)

section Programs
variable [Zero R] [Sub R] [SMul ℚ R]

def dProbe (j : s.g.Dense) : Prog I R R :=
  if s.dense (u.x e) ∧ s.idx (u.x e) = j.2 then
    Prog.scale (s.keep (u.x e)) (Exec.marginal (s.probQ u j.1) l e)
  else .done 0

def sProbe (X : s.g.Diag) : Prog I R R :=
  if s.sparse (u.x e) then Prog.scale s.ξ (Exec.marginal (s.probQ u X) l e)
  else .done 0

def pProbe : Prog I R R :=
  if s.sparse (u.x e) then
    let c := cuts e ∅ (s.ordered u l)
    increment (s.raised u c.2) (s.raised u c.1) l
  else .done 0

def dWeight (j : s.g.Dense) := s.g.mult (.inr (.inl (j,false))) - s.g.mult (.inr (.inl (j,true)))
def sWeight (X : s.g.Diag) := s.g.mult (.inr (.inr (.inl X)))
def pWeight := -s.g.mult (.inr (.inr (.inr ())))

def probe [Add R] : Prog I R R :=
  ((Prog.sumAll (fun j => Prog.scale (s.dWeight j) (s.dProbe u l e j))).plus
    (Prog.sumAll (fun X => Prog.scale (s.sWeight X) (s.sProbe u l e X)))).plus
    (Prog.scale s.pWeight (s.pProbe u l e))

end Programs

variable (E : Env I ℝ) (hl : Full l)
include hl

lemma dProbe_mean (j : s.g.Dense) :
    (s.dProbe u l e j).mean E id =
      (s.g.p j.2:ℝ) / u.real e * s.denseGrad u l E.value j e := by
  unfold dProbe denseGrad
  split
  · rename_i h
    rw [Prog.mean_scale,Exec.marginal_mean _ _ E e hl,keep,h.2,Rat.cast_div]
    rfl
  simp [Prog.mean]

lemma sProbe_mean (X : s.g.Diag) :
    (s.sProbe u l e X).mean E id = (s.ξ:ℝ) * s.sparseGrad u l E.value X e := by
  unfold sProbe sparseGrad
  split
  · rw [Prog.mean_scale,Exec.marginal_mean _ _ E e hl]
    rfl
  simp [Prog.mean]

lemma pProbe_mean :
    (s.pProbe u l e).mean E id = s.price u l E.value e := by
  rw [pProbe]
  split
  · dsimp only
    rw [increment_mean,price,gains,k,k,sub_sub_sub_cancel_right]
    rfl
  rename_i he
  have ho : e ∉ (s.ordered u l).toFinset := by
    simpa only [List.mem_toFinset,(s.ordered_spec u l hl).2.1 e] using he
  rw [price,gains_off _ ho]
  rfl

theorem probe_mean [Fintype I] :
    (s.probe u l e).mean E id = s.meanDir u l E.value e := by
  simp only [probe,Prog.mean_plus,Prog.mean_sumAll,Prog.mean_scale,s.dProbe_mean u l e E hl,
    s.sProbe_mean u l e E hl,s.pProbe_mean u l e E hl]
  simp only [meanDir,Compare.direction,densePrice,sparsePrice,grid,Mesh.rows,Mesh.weights,
    dWeight,sWeight,pWeight,Rat.cast_neg,Rat.cast_sub,Finset.mul_sum,neg_mul,← sub_eq_add_neg]
  refine congrArg₂ (fun a b : ℝ => a-b) (congrArg₂ (· + ·) ?_ ?_) rfl
  · apply Finset.sum_congr rfl
    intro j _
    ring
  apply Finset.sum_congr rfl
  intro X _
  ring

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.probe_mean
