import ProductTable

/-! Evaluation of all ordinary LP constraints for a product substitution. -/
noncomputable section
namespace Tight.FiniteLP.ProductMap
open Tight.Sampling Tight.Compare Mesh
variable {I : Type} [DecidableEq I] [Fintype I] {g : Mesh}
  (P : ProductMap g I) (l : List I) (f : Finset I → ℝ) (t : ℝ)

def assignment : g.Var → ℝ
  | none => t
  | some (.inl (b,X)) => P.val l f b X
  | some (.inr (X,i)) => P.slopeAt l f X.val i

@[simp] lemma eval_U (b : Bool) (X : g.Node) :
    ev (g.U b X) (P.assignment l f t) = P.val l f b X :=
  ev_unit _ _

@[simp] lemma eval_s (X : g.Diag) (i : g.Axis) :
    ev (g.s X i) (P.assignment l f t) = P.slopeAt l f X.val i :=
  ev_unit _ _

@[simp] lemma eval_slope (b : Bool) (X : g.Node) (i : g.Axis) :
    ev (g.slope b X i) (P.assignment l f t) =
      g.m * (P.val l f b (g.step X i) - P.val l f b X) := by
  simp [Mesh.slope]

@[simp] lemma eval_D (X : g.Node) :
    ev (g.D X) (P.assignment l f t) = P.val l f true X - P.val l f false X := by
  simp [D]

variable {l f t}

lemma ordinary (hl : Full l) (hf : Submodular f) (hn : ∀ U, 0 ≤ f U)
    (ht : ∀ X : g.Diag, g.candidate X → P.val l f false X.val ≤ t) (r : g.Normal) :
    0 ≤ ev (g.normal r) (P.assignment l f t) := by
  rcases r with ⟨b,X⟩ | ⟨b,X,i,j⟩ | ⟨X,i⟩ | ⟨X,i,_ | _⟩ | X
  · rw [normal,eval_U]
    exact draw_nonneg hn (P.range _ _)
  · simp only [normal]
    split
    · rename_i h
      rw [ev_sub,eval_slope,eval_slope,sub_nonneg]
      exact mul_le_mul_of_nonneg_left (P.val_DR hl hf b h.1 h.2.1 h.2.2) g.mpos.le
    simp
  · simp only [normal]
    split
    · rename_i h
      rw [ev_sub,eval_D,eval_D,sub_nonneg]
      exact P.diff_down hl hf h
    simp
  · simp only [normal]
    split
    · rename_i h
      rw [ev_sub,eval_slope,eval_s,sub_nonneg]
      have he := (P.sandwich hl hf (edge_prev h)).1
      rwa [step_prev h] at he ⊢
    simp
  · simp only [normal]
    split
    · rename_i h
      rw [ev_sub,eval_slope,eval_s,sub_nonneg]
      exact (P.sandwich hl hf h).2
    simp
  simp only [normal]
  split
  · rename_i h
    rw [ev_sub,ev_unit,eval_U,sub_nonneg]
    exact ht X h
  simp

end Tight.FiniteLP.ProductMap
#print axioms Tight.FiniteLP.ProductMap.ordinary
