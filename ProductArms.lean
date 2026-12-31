import ProductStage

noncomputable section
namespace Tight.FiniteLP.Stage
open Tight.Sampling Tight.Compare Finset
variable {I : Type} [DecidableEq I] [Fintype I]
  (s : Stage) (u : Point I) (O : Finset I) (l : List I) (f : Finset I → ℝ)

def denseGrad (j : s.g.Dense) (e : I) : ℝ :=
  if s.dense (u.x e) ∧ s.idx (u.x e) = j.2 then partialValue l f (s.base u j.1) e else 0

def sparseGrad (X : s.g.Diag) (e : I) : ℝ :=
  if s.sparse (u.x e) then partialValue l f (s.base u X) e else 0

def grid (t : ℝ) (π : I → ℝ) :=
  s.g.rows ((s.product u O).assignment l f t) u.real (vertex O)
    (s.denseGrad u l f) (s.sparseGrad u l f) π

variable (t : ℝ) (π : I → ℝ)

lemma arms : ArmSlopes (s.grid u O l f t π) := by
  constructor
  · intro j e
    change s.denseGrad u l f j e = 0 ∨ u.real e ≠ 0
    unfold denseGrad
    split
    · rename_i h
      exact Or.inr (ne_of_gt (show (0:ℝ) < u.x e by
        exact_mod_cast s.c.property.1.trans_le h.1))
    exact Or.inl rfl
  · intro j
    simp only [grid,Mesh.rows,ProductMap.eval_s,ProductMap.slopeAt,product_diag]
    apply sum_congr rfl
    intro e _
    by_cases h : s.dense (u.x e) ∧ s.idx (u.x e) = j.2
    · by_cases he : e ∈ O <;>
        simp [product,rate,denseGrad,label,keep,vertex,Point.real,h,h.1,h.2,he]
    simp [product,rate,denseGrad,h]
  intro j
  simp only [grid,Mesh.rows,ProductMap.eval_s,ProductMap.slopeAt,product_diag,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : s.dense (u.x e) ∧ s.idx (u.x e) = j.2
  · simp [product,rate,denseGrad,h]
    ring
  simp [product,rate,denseGrad,h]

lemma sparse_slope (X : s.g.Diag) : (s.grid u O l f t π).sb X =
    (s.ξ:ℝ) * ∑ e, s.sparseGrad u l f X e * u.real e := by
  simp only [grid,Mesh.rows,ProductMap.eval_s,ProductMap.slopeAt,product_diag,mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases h : s.sparse (u.x e)
  · simp [product,rate,sparseGrad,h,Point.real]
    ring
  simp [product,rate,sparseGrad,h]

lemma sparse_shift (hl : Full l) (hf : Submodular f) (X : s.g.Diag) :
    (s.grid u O l f t π).diff X ≤ (s.ξ:ℝ) * ∑ e, s.sparseGrad u l f X e * vertex O e := by
  simp only [grid,Mesh.rows,ProductMap.eval_D]
  refine ((s.product u O).upper_tangent hl hf X.val).trans_eq ?_
  rw [product_diag,mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases h : s.sparse (u.x e) <;> by_cases he : e ∈ O <;>
    simp [product,Stage.shift,sparseGrad,vertex,h,he]

end Tight.FiniteLP.Stage
#print axioms Tight.FiniteLP.Stage.arms
#print axioms Tight.FiniteLP.Stage.sparse_slope
#print axioms Tight.FiniteLP.Stage.sparse_shift
